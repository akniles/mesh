package mesh.direct;

import java.io.BufferedWriter;
import java.io.IOException;
import java.net.*;
import java.nio.file.*;
import java.util.*;

public final class MeshRuntime {
    static final long PUMP_MS = 100;
    static final String[] EVENTS = {"link_up","offline","message","online","link_down"};
    static final double[] DEFAULT_P = {.65,.22,.80,.28,.22};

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
        final long sent;
        long delivered=-1, confirmed=-1;
        Message(int from,int to,int sequence,long sent){
            this.from=from;this.to=to;this.sequence=sequence;this.sent=sent;
        }
    }

    static final class Node {
        final int id;
        final Path folder;
        Chat app;
        InetSocketAddress address;
        boolean online=true;
        int epoch;
        Node(int id,Path folder){this.id=id;this.folder=folder;}
        InetSocketAddress nextAddress() {
            byte[] ip={10,0,(byte)(id>>>8),(byte)id};
            try { return new InetSocketAddress(InetAddress.getByAddress(ip),20000+Math.floorMod(++epoch,40000)); }
            catch(UnknownHostException e){throw new AssertionError(e);}
        }
    }

    static final class World implements AutoCloseable {
        final Path root=Files.createTempDirectory("mesh-runtime-");
        final PriorityQueue<Scheduled> queue=new PriorityQueue<>();
        final Node[] nodes;
        final boolean[][] links, oneWayBlock;
        final int[][] known;
        final Random events, packets;
        final double loss;
        final ArrayList<Message> messages=new ArrayList<>();
        final Map<Long,List<Message>> streams=new HashMap<>();
        final long[] attempted=new long[5], applied=new long[5];
        long now=1, ordinal, emitted, transmitted, lost, unreachable, inFlightDrop, staleAddress, acceptedAtTransport;

        World(int size,long seed,double loss)throws Exception {
            this.loss=loss;events=new Random(seed);packets=new Random(seed^0x39e64415bEL);
            nodes=new Node[size];links=new boolean[size][size];oneWayBlock=new boolean[size][size];known=new int[size][];
            for(int i=0;i<size;i++) {
                nodes[i]=new Node(i,root.resolve("node-"+i));
                known[i]=size==2?new int[]{1-i}:new int[]{(i+1)%size,(i+size-1)%size};
                open(nodes[i]);
            }
            for(Node a:nodes)for(int b:known[a.id])a.app.add(nodes[b].app.link());
        }

        void open(Node n)throws Exception {
            n.address=n.nextAddress();
            n.app=new Chat(n.folder.toFile(),c->new Net(c,()->now,(payload,dst)->emit(n,payload,dst)),false);
            if(n.app.me==null)n.app.setup("node-"+n.id,false);
            n.app.network(n.online?"WIFI":"OFFLINE",n.address);
        }
        void restart(int i)throws Exception {
            Node n=nodes[i];n.app.close();open(n);
        }
        void online(int i,boolean up){
            Node n=nodes[i];
            n.online=up;
            if(up)n.address=n.nextAddress();
            else for(int j=0;j<nodes.length;j++)links[i][j]=links[j][i]=false;
            n.app.network(up?"WIFI":"OFFLINE",n.address);
        }
        void at(long time,Action action){queue.add(new Scheduled(time,ordinal++,action));}
        void runTo(long time)throws Exception {
            while(!queue.isEmpty()&&queue.peek().time<=time){
                Scheduled e=queue.remove();now=e.time;e.action.run();
            }
            now=time;
        }
        void pumps(long first,long end){
            for(long t=first;t<=end;t+=PUMP_MS)
                at(t,()->{for(Node n:nodes)n.app.net.pump();});
        }
        boolean connected(Node from,Node to){
            return from.online&&to.online&&links[from.id][to.id]&&!oneWayBlock[from.id][to.id];
        }
        void emit(Node from,byte[] payload,InetSocketAddress dst){
            ++emitted;
            boolean broadcast=dst.getPort()==Net.PORT&&"255.255.255.255".equals(dst.getAddress().getHostAddress());
            if(broadcast) {
                for(Node to:nodes)if(connected(from,to))schedulePacket(from,to,payload,true);
            } else {
                byte[] ip=dst.getAddress().getAddress();
                if(ip.length!=4||ip[0]!=10||ip[1]!=0){++unreachable;return;}
                int i=(ip[2]&255)*256+(ip[3]&255);
                if(i>=nodes.length){++unreachable;return;}
                Node to=nodes[i];
                if(!to.address.equals(dst)){++staleAddress;return;}
                if(!connected(from,to)){++unreachable;return;}
                schedulePacket(from,to,payload,false);
            }
        }
        void schedulePacket(Node from,Node to,byte[] packet,boolean broadcast){
            ++transmitted;
            if(packets.nextDouble()<loss){++lost;return;}
            InetSocketAddress src=from.address,dst=to.address;
            at(now+20+packets.nextInt(61),()->{
                if(!connected(from,to)||!from.address.equals(src)||!to.address.equals(dst)){++inFlightDrop;return;}
                ++acceptedAtTransport;
                to.app.net.onDatagram(packet,src,broadcast);
                observe(from,to);
            });
        }
        static long key(int a,int b){return ((long)a<<32)|b;}
        Message message(int from,int to)throws Exception {
            Node a=nodes[from],b=nodes[to];
            List<Message> stream=streams.computeIfAbsent(key(from,to),k->new ArrayList<>());
            Message m=new Message(from,to,stream.size()+1,now);
            a.app.send(b.app.me.id,"message-"+from+"-"+to+"-"+m.sequence);
            stream.add(m);messages.add(m);
            return m;
        }
        // Observe the actual application stores, never infer delivery from a link or packet.
        void observe(Node peer,Node local){
            Chat.Peer p=local.app.peers.get(peer.app.me.id);
            if(p==null)return;
            mark(streams.get(key(peer.id,local.id)),p.received,false);
            mark(streams.get(key(local.id,peer.id)),p.ack,true);
        }
        void mark(List<Message> stream,int count,boolean ack){
            if(stream==null)return;
            count=Math.min(count,stream.size());
            for(int i=count-1;i>=0;i--){
                Message m=stream.get(i);
                if(ack){if(m.confirmed>=0)break;m.confirmed=now;}
                else {if(m.delivered>=0)break;m.delivered=now;}
            }
        }
        // Randomness for the environment is independent of packet loss and app actions.
        void stochastic(int turns,int opportunities,long turnMs,double[] p){
            for(int turn=0;turn<turns;turn++)for(int k=0;k<opportunities;k++)for(int event=0;event<p.length;event++) {
                if(events.nextDouble()>=p[event])continue;
                int a=events.nextInt(nodes.length);
                int b=known[a][events.nextInt(known[a].length)];
                int kind=event;
                long when=1+turn*turnMs+events.nextInt((int)turnMs);
                at(when,()->external(kind,a,b));
            }
        }
        void external(int kind,int a,int b)throws Exception {
            ++attempted[kind];
            switch(kind) {
                case 0:
                    if(!nodes[a].online||!nodes[b].online||links[a][b])return;
                    links[a][b]=links[b][a]=true;break;
                case 1:
                    if(!nodes[a].online)return;
                    online(a,false);break;
                case 2:
                    if(!nodes[a].online)return;
                    message(a,b);break;
                case 3:
                    if(nodes[a].online)return;
                    online(a,true);break;
                case 4:
                    if(!links[a][b])return;
                    links[a][b]=links[b][a]=false;break;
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
            w.links[0][1]=w.links[1][0]=true;
            w.pumps(1,45000);w.runTo(8001);
            w.oneWayBlock[1][0]=true;
            Message a=w.message(0,1);w.runTo(11501);
            require(a.delivered>=0&&a.confirmed<0,"receive must precede confirmation during ACK outage");
            require(w.nodes[1].app.peers.get(w.nodes[0].app.me.id).received==1,"retry duplicated the message");
            w.restart(1);
            require(w.nodes[1].app.peers.get(w.nodes[0].app.me.id).received==1,"restart lost the receipt state");
            w.oneWayBlock[1][0]=false;w.runTo(28001);
            require(a.confirmed>=0&&a.confirmed>a.delivered,"sender failed to recover end-to-end ACK");
            require(w.nodes[1].app.peers.get(w.nodes[0].app.me.id).received==1,"restart/retry duplicated the message");

            // A live 0–2–1 path doesn't imply forwarding in the current app.
            w.links[0][1]=w.links[1][0]=false;
            w.links[0][2]=w.links[2][0]=w.links[1][2]=w.links[2][1]=true;
            Message b=w.message(0,1);w.runTo(38001);
            require(b.delivered<0&&b.confirmed<0,"app shouldn't deliver through an unimplemented relay");
            w.links[0][1]=w.links[1][0]=true;w.runTo(45000);
            require(b.delivered>=38001&&b.confirmed>=b.delivered,"direct reconnection failed");
            System.out.printf(Locale.ROOT,"PASS ACK outage: delivered at %d ms, confirmed at %d ms; one stored copy after restart.%n",a.delivered,a.confirmed);
            System.out.printf(Locale.ROOT,"PASS 0–2–1 stayed queued; direct reconnect: delivered at %d ms, confirmed at %d ms.%n",b.delivered,b.confirmed);
        }
    }
    static long percentile(List<Long> values,int pct){
        Collections.sort(values);return values.isEmpty()?-1:values.get((values.size()*pct+99)/100-1);
    }
    static void report(World w,int turns,int opportunities,long turnMs,long drainMs,long seed,double[] p){
        List<Long> delivery=new ArrayList<>(),receipt=new ArrayList<>();
        for(Message m:w.messages){
            require(m.confirmed<0||m.delivered>=0&&m.confirmed>=m.delivered,"false or premature app receipt");
            if(m.delivered>=0)delivery.add(m.delivered-m.sent);
            if(m.confirmed>=0)receipt.add(m.confirmed-m.sent);
        }
        System.out.print("nodes,turns,opportunities,turn_ms,drain_ms,seed,loss,p1,p2,p3,p4,p5,sent,delivered,confirmed,delivered_unconfirmed,delivery_p50_ms,delivery_p95_ms,confirm_p50_ms,confirm_p95_ms,emitted,transmitted,random_lost,unreachable,stale_endpoint,inflight_dropped,arrived");
        for(String event:EVENTS)System.out.print(","+event+"_attempted,"+event+"_applied");
        System.out.println();
        System.out.printf(Locale.ROOT,"%d,%d,%d,%d,%d,%d,%.5f",w.nodes.length,turns,opportunities,turnMs,drainMs,seed,w.loss);
        for(double prob:p)System.out.printf(Locale.ROOT,",%.5f",prob);
        System.out.printf(Locale.ROOT,",%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d",
            w.messages.size(),delivery.size(),receipt.size(),delivery.size()-receipt.size(),
            percentile(delivery,50),percentile(delivery,95),percentile(receipt,50),percentile(receipt,95),
            w.emitted,w.transmitted,w.lost,w.unreachable,w.staleAddress,w.inFlightDrop,w.acceptedAtTransport);
        for(int i=0;i<EVENTS.length;i++)System.out.printf(Locale.ROOT,",%d,%d",w.attempted[i],w.applied[i]);
        System.out.println();
    }
    static void reportMessages(World w,Path output)throws IOException {
        try(BufferedWriter writer=Files.newBufferedWriter(output)) {
            writer.write("from,to,sequence,sent_ms,delivered_ms,confirmed_ms\n");
            for(Message m:w.messages)
                writer.write(m.from+","+m.to+","+m.sequence+","+m.sent+","+m.delivered+","+m.confirmed+"\n");
        }
    }
    static double probability(String s){
        double x=Double.parseDouble(s);
        if(!Double.isFinite(x)||x<0||x>1)throw new IllegalArgumentException("Invalid probability: "+s);
        return x;
    }
    public static void main(String[] args)throws Exception {
        if(args.length==1&&args[0].equals("--self-test")){scripted();return;}
        int nodes=12,turns=100,opportunities=4,turnMs=500,drainMs=20000;
        long seed=42;double loss=.20;double[] p=DEFAULT_P.clone();
        Path messageCsv=null;
        for(int i=0;i<args.length;i+=2){
            String key=args[i];
            if(key.equals("--help")) {
                System.out.println("--self-test or --nodes N --turns N --opportunities N --turn-ms N --drain-ms N --seed N --loss P --p1 P .. --p5 P --messages-csv FILE");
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
                default:
                    if(key.matches("--p[1-5]"))p[key.charAt(3)-'1']=probability(value);
                    else throw new IllegalArgumentException("Unknown option "+key);
            }
        }
        if(nodes<2||nodes>128||turns<1||opportunities<1||turnMs<1||drainMs<0||
           (long)turns*opportunities>20000||(long)turns*turnMs+drainMs>2000000)
            throw new IllegalArgumentException("Scenario size out of bounds");
        try(World w=new World(nodes,seed,loss)){
            long end=1L+(long)turns*turnMs+drainMs;
            w.stochastic(turns,opportunities,turnMs,p);
            w.pumps(1,end);w.runTo(end);report(w,turns,opportunities,turnMs,drainMs,seed,p);
            if(messageCsv!=null)reportMessages(w,messageCsv);
        }
    }
}
