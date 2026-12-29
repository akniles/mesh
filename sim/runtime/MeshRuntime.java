package mesh.core;

import java.io.BufferedWriter;
import java.io.IOException;
import java.net.*;
import java.nio.file.*;
import java.util.*;

public final class MeshRuntime {
    static final long PUMP_MS = 100;
    static final String[] EVENTS = {"link_up","offline","message","online","link_down","invite"};
    static final double[] DEFAULT_P = {.65,.22,.80,.28,.22,.12};

    interface Action { void run() throws Exception; }
    static final class Scheduled implements Comparable<Scheduled> {
        final long time, order;
        final Action action;
        Scheduled(long time,long order,Action action){this.time=time;this.order=order;this.action=action;}
        public int compareTo(Scheduled b){
            int c=Long.compare(time,b.time);return c==0?Long.compare(order,b.order):c;
        }
    }

    static final class Message {
        final int from,to,sequence;
        final boolean senderOnline, recipientOnline;
        final long sent;
        long delivered=-1, confirmed=-1;
        boolean deliveredViaPeer;
        Message(int from,int to,int sequence,long sent,boolean senderOnline,boolean recipientOnline){
            this.from=from;this.to=to;this.sequence=sequence;this.sent=sent;
            this.senderOnline=senderOnline;this.recipientOnline=recipientOnline;
        }
    }

    static final class Node {
        final int id;
        final Path folder;
        SimApp app;
        final SimApp.Memory memory=new SimApp.Memory();
        InetSocketAddress address;
        boolean online=true;
        int epoch;
        long wireBytes, udpPayloadBytes, udpCalls;
        Node(int id,Path folder){this.id=id;this.folder=folder;}
        InetSocketAddress nextAddress() {
            byte[] ip={10,0,(byte)(id>>>8),(byte)id};
            try { return new InetSocketAddress(InetAddress.getByAddress(ip),20000+Math.floorMod(++epoch,40000)); }
            catch(UnknownHostException e){throw new AssertionError(e);}
        }
    }

    static final class Graph {
        final String label;
        final boolean[][] edge;
        final int[][] candidates;
        final int count,maxDegree;
        Graph(String label,boolean[][] edge){
            this.label=label;this.edge=edge;
            int n=edge.length,total=0,max=0;
            candidates=new int[n][];
            for(int u=0;u<n;u++){
                int[] possible=new int[n-1];int used=0;
                for(int v=0;v<n;v++)if(edge[u][v])possible[used++]=v;
                candidates[u]=Arrays.copyOf(possible,used);
                total+=used;max=Math.max(max,used);
            }
            count=total/2;maxDegree=max;
        }
        static void connect(boolean[][] edges,int a,int b){edges[a][b]=edges[b][a]=true;}
        static final class Candidate {
            final int a,b;final double priority;
            Candidate(int a,int b,double priority){this.a=a;this.b=b;this.priority=priority;}
        }
        static Graph generate(String type,int n,int degree,long seed){
            boolean[][] edges=new boolean[n][n];
            if(type.equals("ring")){
                for(int i=0;i<n;i++)connect(edges,i,(i+1)%n);
                return new Graph(type,edges);
            }
            if(type.equals("complete")){
                for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)connect(edges,a,b);
                return new Graph(type,edges);
            }
            if(!Arrays.asList("random","clustered","hubs").contains(type))
                throw new IllegalArgumentException("Unknown graph: "+type);
            Random rng=new Random(seed^0x6a09e667f3bcc909L);
            List<Candidate> all=new ArrayList<>();
            int clusterSize=Math.max(2,n/4),hubs=Math.max(1,n/10);
            for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
                double weight=1;
                if(type.equals("clustered")&&a/clusterSize==b/clusterSize)weight=12;
                if(type.equals("hubs")&&(a<hubs||b<hubs))weight=12;
                all.add(new Candidate(a,b,-Math.log1p(-rng.nextDouble())/weight));
            }
            all.sort(Comparator.comparingDouble(e->e.priority));
            for(int i=0;i<n*degree/2;i++){Candidate e=all.get(i);connect(edges,e.a,e.b);}
            return new Graph(type,edges);
        }
        static Graph load(Path path,int n)throws IOException {
            boolean[][] edges=new boolean[n][n];
            int line=0;
            for(String raw:Files.readAllLines(path)){
                line++;String s=raw.trim();
                if(s.isEmpty()||s.startsWith("#"))continue;
                String[] ab=s.split("[,\\s]+",-1);
                if(ab.length!=2)throw new IllegalArgumentException("Expected u,v at line "+line);
                int a=Integer.parseInt(ab[0]),b=Integer.parseInt(ab[1]);
                if(a<0||b<0||a>=n||b>=n||a==b)throw new IllegalArgumentException("Invalid edge at line "+line);
                connect(edges,a,b);
            }
            return new Graph("file",edges);
        }
    }

    // Sorted adjacency gives the same deterministic broadcast order without a V-bit row per node.
    static final class Links {
        final NavigableSet<Integer> neighbors=new TreeSet<>();
        boolean get(int node){return neighbors.contains(node);}
        void set(int node,boolean up){if(up)neighbors.add(node);else neighbors.remove(node);}
        void clear(int node){neighbors.remove(node);}
        void clear(){neighbors.clear();}
        int cardinality(){return neighbors.size();}
    }

    static final class World implements AutoCloseable {
        final Path root=Files.createTempDirectory("mesh-runtime-");
        final PriorityQueue<Scheduled> queue=new PriorityQueue<>();
        final Node[] nodes;
        final Links[] links;
        final BitSet[] oneWayBlock;
        int joined;
        final Graph graph;
        final Map<String,Integer> ids=new HashMap<>();
        final int latencyMin,latencyMax;
        final double remoteInvite;
        final Random events, packets;
        final double loss;
        double currentLoss;
        boolean pairedPackets;
        long packetSeed;
        final ArrayList<Message> messages=new ArrayList<>();
        final Map<Long,List<Message>> streams=new HashMap<>();
        final long[] attempted=new long[EVENTS.length], applied=new long[EVENTS.length];
        long now=1, ordinal, emitted, transmitted, lost, unreachable, inFlightDrop, staleAddress, acceptedAtTransport;
        int offlineSends;
        boolean peerRelays, pacedRelays, compactRelays, packedRelays, useRelayClientDefaults;
        int directGraceMs, advertisedCopies=PeerRelay.COPIES;
        long wireBytes, offeredBytes;
        // Replaces the LAN link model with another packet fate (e.g. MeshWan's internet with NAT).
        interface Underlay { void emit(Node from,byte[] payload,InetSocketAddress dst); }
        Underlay underlay;

        World(int size,long seed,double loss)throws Exception {
            this(Graph.generate("ring",size,2,seed),seed,loss,20,80,2,.15);
        }
        World(int capacity,long seed,double loss,int latencyMin,int latencyMax)throws IOException {
            this(capacity,null,seed,loss,latencyMin,latencyMax,0);
        }
        private World(int capacity,Graph graph,long seed,double loss,int latencyMin,int latencyMax,double remoteInvite)throws IOException {
            this.graph=graph;this.loss=loss;this.currentLoss=loss;this.packetSeed=seed;this.latencyMin=latencyMin;this.latencyMax=latencyMax;this.remoteInvite=remoteInvite;
            events=new Random(seed);packets=new Random(seed^0x39e64415bEL);
            nodes=new Node[capacity];links=new Links[capacity];oneWayBlock=new BitSet[capacity];
        }
        World(Graph graph,long seed,double loss,int latencyMin,int latencyMax,int initialContacts,double remoteInvite)throws Exception {
            this(graph.edge.length,graph,seed,loss,latencyMin,latencyMax,remoteInvite);
            try {
                for(int i=0;i<nodes.length;i++)join();
                Random initial=new Random(seed^0xbb67ae8584caa73bL);
                for(Node a:nodes){
                    int[] candidates=graph.candidates[a.id].clone();
                    for(int i=0;i<Math.min(initialContacts,candidates.length);i++){
                        int j=i+initial.nextInt(candidates.length-i);
                        int b=candidates[j];candidates[j]=candidates[i];candidates[i]=b;
                        invite(a.id,b);
                    }
                }
            } catch(Exception failure) {
                try{close();}catch(IOException cleanup){failure.addSuppressed(cleanup);}
                throw failure;
            }
        }
        int join()throws Exception {
            int id=joined;
            Node n=new Node(id,root.resolve("node-"+id));nodes[id]=n;
            open(n);ids.put(n.app.me().id,id);links[id]=new Links();oneWayBlock[id]=new BitSet();
            ++joined;
            return id;
        }
        void setLink(int a,int b,boolean up){links[a].set(b,up);links[b].set(a,up);}

        boolean invite(int a,int b)throws Exception {
            if(a==b)return false;
            SimApp app=nodes[a].app;
            if(app.peers.containsKey(nodes[b].app.me().id))return false;
            app.node.add(nodes[b].app.node.invitation());
            return true;
        }

        void open(Node n)throws Exception {
            n.address=n.nextAddress();
            n.app=new SimApp(n.folder.toFile(),c->new Net(c,()->now,(payload,dst)->emit(n,payload,dst)),n.memory);
            if(n.app.me()==null)n.app.setup("node-"+n.id);
            if(peerRelays){
                n.app.node.enableRelay();
                if(!useRelayClientDefaults){
                    n.app.node.relay.paced=pacedRelays;n.app.node.relay.compact=compactRelays;n.app.node.relay.packed=packedRelays;
                    n.app.node.relay.directGraceMs=directGraceMs;n.app.node.relay.advertisedCopies=advertisedCopies;
                }
            }
            n.app.node.network(n.online?"WIFI":"OFFLINE",n.address);
        }
        void restart(int i)throws Exception {
            Node n=nodes[i];n.app.close();open(n);
        }
        void online(int i,boolean up){
            Node n=nodes[i];
            n.online=up;
            if(up)n.address=n.nextAddress();
            else {
                for(int j:links[i].neighbors)links[j].clear(i);
                links[i].clear();
            }
            n.app.node.network(up?"WIFI":"OFFLINE",n.address);
        }
        void at(long time,Action action){queue.add(new Scheduled(time,ordinal++,action));}
        void next()throws Exception {Scheduled e=queue.remove();now=e.time;e.action.run();}
        void runTo(long time)throws Exception {
            while(!queue.isEmpty()&&queue.peek().time<=time)next();
            now=time;
        }
        void pumps(long first,long end){
            for(long t=first;t<=end;t+=PUMP_MS)
                at(t,this::pumpNodes);
        }
        void pumpNodes()throws Exception {for(int i=0;i<joined;i++)nodes[i].app.net.pump();}
        boolean connected(Node from,Node to){
            return from.online&&to.online&&links[from.id].get(to.id)&&!oneWayBlock[from.id].get(to.id);
        }
        void emit(Node from,byte[] payload,InetSocketAddress dst){
            ++emitted;offeredBytes+=payload.length;
            ++from.udpCalls;from.udpPayloadBytes+=payload.length;
            if(underlay!=null){underlay.emit(from,payload,dst);return;}
            boolean broadcast=dst.getPort()==Net.PORT&&"255.255.255.255".equals(dst.getAddress().getHostAddress());
            if(broadcast) {
                for(int i:links[from.id].neighbors)
                    if(connected(from,nodes[i]))schedulePacket(from,nodes[i],payload,true);
            } else {
                byte[] ip=dst.getAddress().getAddress();
                if(ip.length!=4||ip[0]!=10||ip[1]!=0){++unreachable;return;}
                int i=(ip[2]&255)*256+(ip[3]&255);
                if(i>=joined){++unreachable;return;}
                Node to=nodes[i];
                if(!to.address.equals(dst)){++staleAddress;return;}
                if(!connected(from,to)){++unreachable;return;}
                schedulePacket(from,to,payload,false);
            }
        }
        // Shared synthetic fate for the same directed link and simulated millisecond.
        // Independent streams for fate and latency; policy packet volume does not shift them.
        static long mix(long z){
            z=(z^(z>>>30))*0xbf58476d1ce4e5b9L;
            z=(z^(z>>>27))*0x94d049bb133111ebL;
            return z^(z>>>31);
        }
        void schedulePacket(Node from,Node to,byte[] packet,boolean broadcast){
            ++transmitted;wireBytes+=packet.length;from.wireBytes+=packet.length;
            long bucket=pairedPackets?mix(packetSeed^mix(now)^key(from.id,to.id)):0;
            double draw=pairedPackets?(bucket>>>11)*0x1.0p-53:packets.nextDouble();
            if(draw<currentLoss){++lost;return;}
            InetSocketAddress src=from.address,dst=to.address;
            int spread=latencyMax-latencyMin+1;
            int latency=latencyMin+(pairedPackets?(int)Math.floorMod(mix(bucket^0xd1b54a32d192ed03L),(long)spread):packets.nextInt(spread));
            at(now+latency,()->{
                if(!connected(from,to)||!from.address.equals(src)||!to.address.equals(dst)){++inFlightDrop;return;}
                ++acceptedAtTransport;
                String logical=to.app.net.onDatagram(packet,src,broadcast);
                if(logical!=null&&ids.containsKey(logical))observe(nodes[ids.get(logical)],to,!logical.equals(from.app.me().id));
            });
        }
        static long key(int a,int b){return ((long)a<<32)|b;}
        Message message(int from,int to)throws Exception {
            Node a=nodes[from],b=nodes[to];
            List<Message> stream=streams.computeIfAbsent(key(from,to),k->new ArrayList<>());
            Message m=new Message(from,to,stream.size()+1,now,a.online,b.online);
            a.app.send(b.app.me().id,"message-"+from+"-"+to+"-"+m.sequence);
            stream.add(m);messages.add(m);
            return m;
        }
        // Observe the actual application stores, never infer delivery from a link or packet.
        void observe(Node peer,Node local,boolean relayed){
            mesh.core.Node.Peer p=local.app.peers.get(peer.app.me().id);
            if(p==null)return;
            mark(streams.get(key(peer.id,local.id)),p.received,false,relayed);
            mark(streams.get(key(local.id,peer.id)),p.ack,true,false);
        }
        void mark(List<Message> stream,int count,boolean ack,boolean relayed){
            if(stream==null)return;
            count=Math.min(count,stream.size());
            for(int i=count-1;i>=0;i--){
                Message m=stream.get(i);
                if(ack){if(m.confirmed>=0)break;m.confirmed=now;}
                else {if(m.delivered>=0)break;m.delivered=now;m.deliveredViaPeer=relayed;}
            }
        }
        // A pre-generated environment schedule stays independent of packet loss and app state.
        void stochastic(int turns,int opportunities,long turnMs,double[] p){
            for(int turn=0;turn<turns;turn++)for(int k=0;k<opportunities;k++)for(int event=0;event<p.length;event++) {
                if(events.nextDouble()>=p[event])continue;
                int a=events.nextInt(nodes.length),kind=event;
                int[] candidates=graph.candidates[a];
                int pick=events.nextInt(Integer.MAX_VALUE);
                boolean remote=events.nextDouble()<remoteInvite;
                int b=candidates.length==0?-1:candidates[pick%candidates.length];
                if(kind==5&&remote){b=pick%(nodes.length-1);if(b>=a)b++;}
                int target=b;
                long when=1+turn*turnMs+events.nextInt((int)turnMs);
                at(when,()->external(kind,a,target,pick));
            }
        }
        void external(int kind,int a,int b,int pick)throws Exception {
            ++attempted[kind];
            switch(kind) {
                case 0:
                    if(b<0||!nodes[a].online||!nodes[b].online||links[a].get(b))return;
                    setLink(a,b,true);break;
                case 1:
                    if(!nodes[a].online)return;
                    online(a,false);break;
                case 2:
                    String[] contacts=nodes[a].app.node.ids();
                    if(contacts.length==0)return;
                    message(a,ids.get(contacts[pick%contacts.length]));
                    if(!nodes[a].online)++offlineSends;
                    break;
                case 3:
                    if(nodes[a].online)return;
                    online(a,true);break;
                case 4:
                    if(b<0||!links[a].get(b))return;
                    setLink(a,b,false);break;
                case 5:
                    if(b<0||!nodes[a].online||!invite(a,b))return;
                    break;
                default:throw new AssertionError();
            }
            ++applied[kind];
        }
        @Override public void close()throws IOException {
            queue.clear();
            for(Node n:nodes)if(n!=null&&n.app!=null)n.app.close();
            try(java.util.stream.Stream<Path> files=Files.walk(root)){
                for(Path f:(Iterable<Path>)files.sorted(Comparator.reverseOrder())::iterator)Files.delete(f);
            }
        }
    }

    static void require(boolean passed,String why){if(!passed)throw new AssertionError(why);}
    static void scripted()throws Exception {
        try(World w=new World(3,42,0)){
            // Start discovered; then suppress only the receiver-to-sender direction.
            w.setLink(0,1,true);
            w.pumps(1,45000);w.runTo(8001);
            w.oneWayBlock[1].set(0,true);
            Message a=w.message(0,1);w.runTo(11501);
            require(a.delivered>=0&&a.confirmed<0,"receive must precede confirmation during ACK outage");
            require(w.nodes[1].app.peers.get(w.nodes[0].app.me().id).received==1,"retry duplicated the message");
            w.restart(1);
            require(w.nodes[1].app.peers.get(w.nodes[0].app.me().id).received==1,"restart lost the receipt state");
            w.oneWayBlock[1].set(0,false);w.runTo(28001);
            require(a.confirmed>=0&&a.confirmed>a.delivered,"sender failed to recover end-to-end ACK");
            require(w.nodes[1].app.peers.get(w.nodes[0].app.me().id).received==1,"restart/retry duplicated the message");

            // A live 0–2–1 path doesn't imply forwarding in the current app.
            w.setLink(0,1,false);
            w.setLink(0,2,true);w.setLink(1,2,true);
            Message b=w.message(0,1);w.runTo(38001);
            require(b.delivered<0&&b.confirmed<0,"app shouldn't deliver through an unimplemented relay");
            w.setLink(0,1,true);w.runTo(45000);
            require(b.delivered>=38001&&b.confirmed>=b.delivered,"direct reconnection failed");
            System.out.printf(Locale.ROOT,"PASS ACK outage: delivered at %d ms, confirmed at %d ms; one stored copy after restart.%n",a.delivered,a.confirmed);
            System.out.printf(Locale.ROOT,"PASS 0–2–1 stayed queued; direct reconnect: delivered at %d ms, confirmed at %d ms.%n",b.delivered,b.confirmed);
        }
    }
    static void discoveryTest()throws Exception {
        try(World w=new World(Graph.generate("complete",3,2,42),42,0,320,320,0,0)){
            w.setLink(0,1,true);
            w.setLink(0,2,true);
            w.pumps(1,14000);w.runTo(3501);
            require(w.emitted==0&&w.nodes[0].app.node.ids().length==0,"a physical link must not import a contact");
            require(w.invite(0,1)&&w.nodes[1].app.node.ids().length==0,"one-sided address book import");
            require(w.nodes[0].app.net.paths.isEmpty(),"import must not create UDP routes");
            Message m=w.message(0,1);w.runTo(14000);
            require(m.confirmed>=m.delivered&&m.delivered>=m.sent+320,"configured delay and peer receipt");
            require(w.nodes[1].app.node.ids().length==1&&w.nodes[2].app.node.ids().length==0,"only authenticated recipient learns sender");
            require(w.nodes[0].app.net.paths.get(w.nodes[1].app.me().id).direct.equals(w.nodes[1].address),"Mesh learned current endpoint");
            System.out.printf(Locale.ROOT,"PASS contact import with no route; authentic datagrams discovered it at 320 ms one-way, delivered +%d ms, confirmed +%d ms.%n",m.delivered-m.sent,m.confirmed-m.sent);
        }
    }

    static void fastHeadTest()throws Exception {
        try(World w=new World(2,42,0,20,20)){
            enablePeerRelay(w);
            w.invite(0,1);w.setLink(0,1,true);w.pumps(1,18000);w.runTo(10001);
            Node a=w.nodes[0], b=w.nodes[1];
            Net.Path route=a.app.net.paths.get(b.app.me().id);
            require(route!=null&&route.direct!=null,"real discovery before send");
            while(route.next-w.now<2300&&w.now<12001)w.runTo(w.now+100);
            require(route.next-w.now>=2300,"test observes a pending idle timer");
            long start=w.now;
            Message first=w.message(0,1),second=w.message(0,1);
            w.runTo(start+2000);
            require(first.delivered>=start&&first.delivered-start<=400,"new head bypasses idle timer");
            require(second.delivered>first.delivered&&second.delivered-start<=850,"next head follows ACK");
            require(first.confirmed>=first.delivered&&second.confirmed>=second.delivered,"end-to-end ACKs");
            require(b.app.peers.get(a.app.me().id).received==2,"no duplicate save");
            System.out.println("PASS known route gets both queued heads promptly, in order, and with end-to-end ACKs");
        }
    }

    static void enablePeerRelay(World w)throws Exception {
        w.peerRelays=true;
        for(int i=0;i<w.nodes.length;i++)w.join();
    }

    static void peerRelayTest(boolean packed)throws Exception {
        // A=0, B=1, C=2. C adds only A. Physical B-C adjacency is independent of contacts.
        try(World w=new World(3,42,0,20,80)){
            w.packedRelays=packed;enablePeerRelay(w);
            w.invite(0,1);w.setLink(0,1,true);
            w.pumps(1,27000);w.runTo(3501);
            w.invite(2,0);w.setLink(0,2,true);w.setLink(1,2,true);
            w.runTo(6001);
            SimApp a=w.nodes[0].app,b=w.nodes[1].app,c=w.nodes[2].app;
            require(c.node.relay.hints.get(a.me().id).get(0).via.id.equals(b.me().id),"A introduced B");
            require(!c.peers.containsKey(b.me().id),"technical neighbor leaked into contacts");
            w.online(0,false);w.setLink(1,2,false);
            Message m=w.message(2,0);w.runTo(7201);
            require(b.node.relay.mail.isEmpty(),"a saved introduction is not a live B-C route");
            w.setLink(1,2,true);w.runTo(8501);
            require(b.node.relay.mail.size()==1&&m.delivered<0&&m.confirmed<0,"relay stored but recipient offline");
            require(!b.peers.containsKey(c.me().id),"deposit leaked sender into relay contacts");
            require(c.node.relay.held.get(a.me().id+":1").size()==1,"sender sees one stored copy");
            w.online(2,false);
            w.restart(1);b=w.nodes[1].app;b.node.enableRelay();
            require(b.node.relay.mail.size()==1,"relay mailbox survived app restart");
            w.online(0,true);w.setLink(0,1,true);
            w.oneWayBlock[0].set(1);
            w.runTo(14001);
            require(m.deliveredViaPeer&&m.delivered>=8501&&m.confirmed<0&&!w.nodes[2].online,"A received while C offline");
            require(a.peers.get(c.me().id).received==1&&b.node.relay.mail.size()==1,"repeated relay delivery deduplicated");
            Net.Path learned=a.net.paths.get(c.me().id);
            require(learned==null||learned.direct==null,"relay address must not become sender's address");
            w.oneWayBlock[0].clear(1);w.runTo(18001);
            require(b.node.relay.mail.isEmpty(),"A acknowledged receipt to B");
            w.online(2,true);w.setLink(0,2,true);w.runTo(24001);
            require(m.confirmed>=18001&&a.peers.get(c.me().id).received==1,"genuine A ACK when direct contact returns");
            System.out.printf(Locale.ROOT,"PASS C → B → A: one durable copy after relay restart, A saved +%d ms after reconnect while C was offline; no extra contacts.%n",m.delivered-8501);
        }

        // Two independently introduced relay identities; one disappears after accepting a copy.
        try(World w=new World(4,77,.20,20,80)){
            w.packedRelays=packed;enablePeerRelay(w);
            w.invite(0,1);w.invite(0,3);w.setLink(0,1,true);w.setLink(0,3,true);
            w.pumps(1,56000);w.runTo(7001);
            w.invite(2,0);w.setLink(0,2,true);w.setLink(1,2,true);w.setLink(2,3,true);
            w.runTo(17001);
            SimApp a=w.nodes[0].app,c=w.nodes[2].app;
            require(c.node.relay.hints.get(a.me().id).size()==2,"two distinct local introductions");
            w.online(0,false);
            Message m=w.message(2,0);w.runTo(32001);
            require(c.node.relay.held.get(a.me().id+":1").size()==2,"two authenticated storage receipts");
            w.online(1,false);w.online(2,false);
            w.online(0,true);w.setLink(0,3,true);w.runTo(47001);
            require(m.delivered>=32001&&m.confirmed<0,"one relay delivered after the other failed");
            System.out.println("PASS two replicas, 20% random datagram loss, one relay disappears and the other delivers.");
        }
    }

    static long percentile(List<Long> values,int pct){
        Collections.sort(values);return values.isEmpty()?-1:values.get((values.size()*pct+99)/100-1);
    }
    static void report(World w,int turns,int opportunities,long turnMs,long drainMs,long seed,double[] p,int deadlineMs,int initialContacts){
        List<Long> delivery=new ArrayList<>(),receipt=new ArrayList<>();
        int deliveredBy=0,confirmedBy=0;
        for(Message m:w.messages){
            require(m.confirmed<0||m.delivered>=0&&m.confirmed>=m.delivered,"false or premature app receipt");
            if(m.delivered>=0)delivery.add(m.delivered-m.sent);
            if(m.confirmed>=0)receipt.add(m.confirmed-m.sent);
            if(m.delivered>=0&&m.delivered-m.sent<=deadlineMs)++deliveredBy;
            if(m.confirmed>=0&&m.confirmed-m.sent<=deadlineMs)++confirmedBy;
        }
        System.out.print("topology,candidate_edges,max_candidate_degree,latency_min_ms,latency_max_ms,initial_contacts,remote_invite,deadline_ms,delivered_by_deadline,confirmed_by_deadline,nodes,turns,opportunities,turn_ms,drain_ms,seed,loss,p1,p2,p3,p4,p5,p6,sent,sent_while_offline,delivered,confirmed,delivered_unconfirmed,delivery_p50_ms,delivery_p95_ms,confirm_p50_ms,confirm_p95_ms,emitted,transmitted,random_lost,unreachable,stale_endpoint,inflight_dropped,arrived");
        for(String event:EVENTS)System.out.print(","+event+"_attempted,"+event+"_applied");
        System.out.print(",peer_relay,delivered_via_peer");
        System.out.println();
        System.out.printf(Locale.ROOT,"%s,%d,%d,%d,%d,%d,%.5f,%d,%d,%d,",w.graph.label,w.graph.count,w.graph.maxDegree,w.latencyMin,w.latencyMax,initialContacts,w.remoteInvite,deadlineMs,deliveredBy,confirmedBy);
        System.out.printf(Locale.ROOT,"%d,%d,%d,%d,%d,%d,%.5f",w.nodes.length,turns,opportunities,turnMs,drainMs,seed,w.loss);
        for(double prob:p)System.out.printf(Locale.ROOT,",%.5f",prob);
        System.out.printf(Locale.ROOT,",%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d",
            w.messages.size(),w.offlineSends,delivery.size(),receipt.size(),delivery.size()-receipt.size(),
            percentile(delivery,50),percentile(delivery,95),percentile(receipt,50),percentile(receipt,95),
            w.emitted,w.transmitted,w.lost,w.unreachable,w.staleAddress,w.inFlightDrop,w.acceptedAtTransport);
        for(int i=0;i<EVENTS.length;i++)System.out.printf(Locale.ROOT,",%d,%d",w.attempted[i],w.applied[i]);
        System.out.print(","+w.peerRelays+","+w.messages.stream().filter(m->m.deliveredViaPeer).count());
        System.out.println();
    }
    static void reportMessages(World w,Path output)throws IOException {
        try(BufferedWriter writer=Files.newBufferedWriter(output)) {
            writer.write("from,to,sequence,sent_ms,delivered_ms,confirmed_ms,delivered_via_peer\n");
            for(Message m:w.messages)
                writer.write(m.from+","+m.to+","+m.sequence+","+m.sent+","+m.delivered+","+m.confirmed+","+m.deliveredViaPeer+"\n");
        }
    }
    static void reportViews(World w,Path output)throws IOException {
        try(BufferedWriter writer=Files.newBufferedWriter(output)) {
            writer.write("from,to,potential_link,packet_link,known_to_app,fresh_endpoint,endpoint_matches\n");
            for(Node a:w.nodes)for(Node b:w.nodes)if(a!=b){
                String id=b.app.me().id;
                Net.Path cached=a.app.net.paths.get(id);
                boolean known=a.app.peers.containsKey(id);
                boolean fresh=a.online&&cached!=null&&cached.direct!=null&&w.now-cached.directAt<9000;
                writer.write(a.id+","+b.id+","+w.graph.edge[a.id][b.id]+","+w.connected(a,b)+","+
                    known+","+fresh+","+(fresh&&cached.direct.equals(b.address))+"\n");
            }
        }
    }

    static double probability(String s){
        double x=Double.parseDouble(s);
        if(!Double.isFinite(x)||x<0||x>1)throw new IllegalArgumentException("Invalid probability: "+s);
        return x;
    }
    public static void main(String[] args)throws Exception {
        if(args.length==1&&args[0].equals("--relay-self-test")){peerRelayTest(false);peerRelayTest(true);return;}
        if(args.length==1&&args[0].equals("--self-test")){scripted();discoveryTest();peerRelayTest(false);fastHeadTest();return;}
        int nodes=12,turns=100,opportunities=4,turnMs=500,drainMs=20000;
        long seed=42;double loss=.20;double[] p=DEFAULT_P.clone();
        Path messageCsv=null,graphFile=null,viewsCsv=null;String topology="random";
        int degree=-1,latencyMin=20,latencyMax=80,deadlineMs=20000,initialContacts=2;
        double remoteInvite=.15;boolean peerRelays=false;
        for(int i=0;i<args.length;i+=2){
            String key=args[i];
            if(key.equals("--help")) {
                System.out.println("--self-test or --nodes N --turns N --opportunities N --turn-ms N --drain-ms N --seed N --loss P --p1 P .. --p6 P --messages-csv FILE --views-csv FILE\n                   --topology ring|random|clustered|hubs|complete --mean-degree N --graph-file EDGES\n                   --latency-min-ms N --latency-max-ms N --deadline-ms N --initial-contacts N --remote-invite P --peer-relay true|false");
                return;
            }
            if(i+1==args.length)throw new IllegalArgumentException("Missing value for "+key);
            String value=args[i+1];
            switch(key){
                case "--nodes":nodes=Integer.parseInt(value);break;
                case "--turns":turns=Integer.parseInt(value);break;
                case "--opportunities":opportunities=Integer.parseInt(value);break;
                case "--turn-ms":turnMs=Integer.parseInt(value);break;
                case "--drain-ms":drainMs=Integer.parseInt(value);break;
                case "--seed":seed=Long.parseLong(value);break;
                case "--loss":loss=probability(value);break;
                case "--messages-csv":messageCsv=Paths.get(value);break;
                case "--views-csv":viewsCsv=Paths.get(value);break;
                case "--topology":topology=value;break;
                case "--graph-file":graphFile=Paths.get(value);break;
                case "--mean-degree":degree=Integer.parseInt(value);break;
                case "--latency-min-ms":latencyMin=Integer.parseInt(value);break;
                case "--latency-max-ms":latencyMax=Integer.parseInt(value);break;
                case "--deadline-ms":deadlineMs=Integer.parseInt(value);break;
                case "--initial-contacts":initialContacts=Integer.parseInt(value);break;
                case "--peer-relay":
                    if(!value.equals("true")&&!value.equals("false"))throw new IllegalArgumentException("--peer-relay needs true or false");
                    peerRelays=Boolean.parseBoolean(value);break;
                case "--remote-invite":remoteInvite=probability(value);break;
                default:
                    if(key.matches("--p[1-6]"))p[key.charAt(3)-'1']=probability(value);
                    else throw new IllegalArgumentException("Unknown option "+key);
            }
        }
        if(nodes<2||nodes>128||turns<1||opportunities<1||turnMs<1||drainMs<0||
           (long)turns*opportunities>20000||(long)turns*turnMs+drainMs>2000000)
            throw new IllegalArgumentException("Scenario size out of bounds");
        if(degree==-1)degree=Math.min(4,nodes-1);
        if(degree<0||degree>=nodes||initialContacts<0||initialContacts>127||latencyMin<1||
           latencyMax<latencyMin||latencyMax>100000||deadlineMs<1||deadlineMs>drainMs)
            throw new IllegalArgumentException("Invalid degree, latency or deadline (deadline must fit in drain)");
        Graph graph=graphFile==null?Graph.generate(topology,nodes,degree,seed):Graph.load(graphFile,nodes);
        try(World w=new World(graph,seed,loss,latencyMin,latencyMax,initialContacts,remoteInvite)){
            w.peerRelays=peerRelays;
            if(peerRelays)for(Node n:w.nodes)n.app.node.enableRelay();
            long end=1L+(long)turns*turnMs+drainMs;
            w.stochastic(turns,opportunities,turnMs,p);
            w.pumps(1,end);w.runTo(end);report(w,turns,opportunities,turnMs,drainMs,seed,p,deadlineMs,initialContacts);
            if(messageCsv!=null)reportMessages(w,messageCsv);
            if(viewsCsv!=null)reportViews(w,viewsCsv);
        }
    }
}
