package mesh.core;

import java.io.*;
import java.nio.file.*;
import java.util.*;

/** Drives the same virtual UDP adapters and actual Mesh applications as MeshRuntime. */
public final class MeshGrowth {
    static final class Config {
        int target=1000,parents=2,tickMs=500,deadlineMs=30000,observationMs=60000,latencyMin=20,latencyMax=80;
        long seed=42;
        double arrivalRate=60,toggle=.04,linkUp=.35,linkDown=.15,send=.10,loss=.20;
        Path messages,replay,profileCsv;
        String profile="legacy";
        boolean oracle,sparseTrials;
        int oracleMaxQueries;
        boolean steady, benchmark, observeContacts;
        int warmupMs=10000,measureMs=20000;
        boolean persistentContacts, noBackground;
        int relayUnderlay, graceMs=2500;
        String relayPolicy="off", pathHint="off", steadyUnderlay="random";
        int relayCopies=PeerRelay.COPIES;
    }

    static final class Profile {
        final Config c;
        final Random rng;
        double level;
        boolean stressed;
        Profile(Config c){this.c=c;rng=new Random(c.seed^0x243f6a8885a308d3L);}
        void step(){
            if(!c.profile.equals("drift"))return;
            // Persistent common cause plus bounded mean-reverting noise.
            if(rng.nextDouble()<(stressed?.18:.10))stressed=!stressed;
            level=Math.max(0,Math.min(1,.80*level+.20*(stressed?1:0)+.16*(rng.nextDouble()-.5)));
        }
        double toggle(){return blend(c.toggle,Math.max(c.toggle,.20));}
        double up(){return blend(c.linkUp,c.linkUp*.30);}
        double down(){return blend(c.linkDown,Math.max(c.linkDown,.65));}
        double loss(){return blend(c.loss,Math.max(c.loss,.55));}
        double blend(double a,double b){return a+level*(b-a);}
    }

    static final class ContactLog {
        static final class Window {
            final long start;
            long end=-1;
            Window(long start){this.start=start;}
        }
        final Map<Long,List<Window>> pairs=new HashMap<>();
        long key(int a,int b){return MeshRuntime.World.key(Math.max(a,b),Math.min(a,b));}
        void change(int a,int b,boolean up,long time){
            List<Window> history=pairs.computeIfAbsent(key(a,b),k->new ArrayList<>());
            if(up)history.add(new Window(time));
            else history.get(history.size()-1).end=time;
        }
        // Physical opportunity, independent of discovery, ACKs and random packet loss.
        long first(int a,int b,long sent,long cutoff,int minPacketMs){
            return first(pairs.get(key(a,b)),sent,cutoff,minPacketMs);
        }
        long first(List<Window> history,long sent,long cutoff,int minPacketMs){
            if(history==null)return -1;
            int lo=0,hi=history.size();
            while(lo<hi){
                int mid=(lo+hi)/2;
                long end=history.get(mid).end;
                if(end>=0&&end<sent+minPacketMs)lo=mid+1;else hi=mid;
            }
            for(int i=lo;i<history.size();i++){
                Window x=history.get(i);
                long start=Math.max(sent,x.start),end=x.end<0?cutoff:Math.min(cutoff,x.end);
                if(start>cutoff)return -1;
                if(end-start>=minPacketMs)return start;
            }
            return -1;
        }
    }

    // Offline reference: earliest possible arrival through physical link windows.
    // Knows the future, ignores loss and queue contention, keeps ciphertext through outages.
    static final class Oracle {
        static final class Edge {
            final int to;
            final List<ContactLog.Window> windows;
            Edge(int to,List<ContactLog.Window> windows){this.to=to;this.windows=windows;}
        }
        final List<List<Edge>> edges=new ArrayList<>();
        final ContactLog contacts;
        final long[] best;
        final int[] seenAt;
        int query;
        final int latency;
        Oracle(ContactLog contacts,int count,int latency){
            this.contacts=contacts;this.latency=latency;best=new long[count];seenAt=new int[count];
            for(int i=0;i<count;i++)edges.add(new ArrayList<>());
            for(Map.Entry<Long,List<ContactLog.Window>> e:contacts.pairs.entrySet()){
                long key=e.getKey();int a=(int)(key>>>32),b=(int)key;
                edges.get(a).add(new Edge(b,e.getValue()));edges.get(b).add(new Edge(a,e.getValue()));
            }
        }
        long earliest(int from,int to,long start,long until){
            // Only initialize vertices reached during this query.
            if(++query==0){Arrays.fill(seenAt,0);++query;}
            // Times <= 301 seconds of drain plus growth fit the long representation.
            PriorityQueue<Long> q=new PriorityQueue<>();
            best[from]=start;seenAt[from]=query;q.add((start<<32)|from);
            while(!q.isEmpty()){
                long item=q.remove(),t=item>>>32;int u=(int)item;
                if(t!=best[u])continue;
                if(u==to)return t;
                for(Edge e:edges.get(u)){
                    long leave=contacts.first(e.windows,t,until,latency);
                    if(leave>=0&&(seenAt[e.to]!=query||leave+latency<best[e.to])){
                        best[e.to]=leave+latency;seenAt[e.to]=query;
                        q.add((best[e.to]<<32)|e.to);
                    }
                }
            }
            return -1;
        }
    }

    static final class Score {
        final long first;
        final boolean eligible, delivered, confirmed;
        Score(MeshRuntime.Message m,long first,long cutoff,int deadline){
            this.first=first;
            eligible=first>=0&&cutoff-first>=deadline;
            delivered=eligible&&m.delivered>=m.sent&&m.delivered-first<=deadline;
            confirmed=eligible&&m.confirmed>=m.sent&&m.confirmed-first<=deadline;
        }
    }

    static final class Growth {
        final Config c;
        final MeshRuntime.World w;
        final Random arrivals, topology, presence, links, messages;
        final ArrayList<Long> possible=new ArrayList<>();
        final List<List<Integer>> seedNeighbors=new ArrayList<>();
        final Random radio;
        final Profile profile;
        final List<String> profileRows=new ArrayList<>();
        long peakRoutingRecords,peakRoutingRecordsTotal,peakContacts,peakRelayMail,peakRelayReceipts;
        final ContactLog contacts=new ContactLog();
        long onlineTrials,offlineTrials,off,on,linkUp,linkDown,linkRemovedOffline,sendAttempts,offlineSends,ticks;
        int online,peakOnline,activeLinks,cohortSize,replayIndex,replayedInvites;
        long growthEnd,offlineAtGrowth,attemptsAtGrowth;
        final List<long[]> workload=new ArrayList<>(); // time, source, destination, sequence
        int[][] steadyContacts;
        long[] steadyOfferCount, steadyWireBefore, benchBytesBefore, benchCallsBefore;
        long environmentHash=0x6a09e667f3bcc909L;
        long measureStartMs,measureEndMs;
        int[][] lastKickHead;
        boolean[][] lastProbeLive;

        Growth(Config c,MeshRuntime.World w)throws IOException{
            if(c.benchmark&&(!c.steady||!c.pathHint.equals("off")||c.oracle||c.replay!=null))
                throw new IllegalArgumentException("Benchmark forbids privileged routes, oracle, and replay invites");
            this.c=c;this.w=w;profile=new Profile(c);
            arrivals=new Random(c.seed^0x9e3779b97f4a7c15L);
            topology=new Random(c.seed^0xd1b54a32d192ed03L);
            presence=new Random(c.seed^0x94d049bb133111ebL);
            links=new Random(c.seed^0x8538bc3cd12905afL);
            messages=new Random(c.seed^0xda942042e4dd58b5L);
            radio=new Random(c.seed^0x632be59bd9b4e019L);
            if(c.replay!=null)try(BufferedReader in=Files.newBufferedReader(c.replay)){
                String header=in.readLine();
                if(header==null||!header.startsWith("from,to,sequence,sent_ms,"))
                    throw new IllegalArgumentException("Expected a growth --messages-csv file");
                for(String line;(line=in.readLine())!=null;){
                    String[] a=line.split(",");
                    workload.add(new long[]{Long.parseLong(a[3]),Integer.parseInt(a[0]),Integer.parseInt(a[1]),Integer.parseInt(a[2])});
                }
            }
        }

        void nextBirth(){
            long gap=Math.max(1,Math.round(-1000*Math.log1p(-arrivals.nextDouble())/c.arrivalRate));
            w.at(w.now+gap,this::birth);
        }
        void birth()throws Exception {
            int id=w.join();++online;
            peakOnline=Math.max(peakOnline,online);
            Set<Integer> selected=new LinkedHashSet<>();
            int k=Math.min(c.parents,id);
            // Floyd's algorithm samples distinct existing parents without redrawing.
            for(int j=id-k;j<id;j++){int b=topology.nextInt(j+1);if(!selected.add(b))selected.add(j);}
            Set<Integer> radioPeers=new LinkedHashSet<>();
            for(int parent:selected){
                List<Integer> nearby=seedNeighbors.get(parent);
                int n=nearby.size();
                if(n>0&&c.relayUnderlay>0){
                    int first=radio.nextInt(n);
                    for(int r=0;r<Math.min(n,c.relayUnderlay);r++){
                        int b=nearby.get((first+r)%n);
                        if(!selected.contains(b))radioPeers.add(b);
                    }
                }
            }
            seedNeighbors.add(new ArrayList<>(selected));
            for(int b:selected){
                seedNeighbors.get(b).add(id);
                possible.add(MeshRuntime.World.key(id,b));
                w.invite(id,b); // One-sided invite; the peer learns the reverse contact from Mesh.
                if(c.persistentContacts&&w.nodes[b].online)setLink(id,b,true);
            }
            for(int b:radioPeers){
                possible.add(MeshRuntime.World.key(id,b));
                if(c.persistentContacts&&w.nodes[b].online)setLink(id,b,true);
            }
            if(w.joined<c.target)nextBirth();
        }
        void benchmarkEvent(int kind,long key){
            if(c.benchmark)environmentHash=MeshRuntime.World.mix(
                environmentHash^MeshRuntime.World.mix(w.now)^MeshRuntime.World.mix(key)^kind);
        }
        void setLink(int a,int b,boolean up){
            benchmarkEvent(up?1:2,MeshRuntime.World.key(a,b));
            w.setLink(a,b,up);
            if(!c.benchmark||c.observeContacts)contacts.change(a,b,up,w.now);
            if(up){++linkUp;++activeLinks;}else{++linkDown;--activeLinks;}
        }
        void submit(int from,int to)throws Exception {
            w.message(from,to);
            if(!w.nodes[from].online)++offlineSends;
        }
        void flip(int id)throws Exception{
            boolean wasOnline=w.nodes[id].online;
            benchmarkEvent(wasOnline?3:4,id);
            if(wasOnline){
                ++off;--online;
                int removed=w.links[id].cardinality();
                activeLinks-=removed;linkRemovedOffline+=removed;
                if(!c.benchmark||c.observeContacts)for(int j:w.links[id].neighbors)contacts.change(id,j,false,w.now);
            }else{++on;++online;}
            w.online(id,!wasOnline);
        }
        void linkTrial(long e,double draw,double upProb,double downProb){
            int a=(int)(e>>>32),b=(int)e;
            if(!w.nodes[a].online||!w.nodes[b].online)return;
            boolean up=w.links[a].get(b);
            if(c.persistentContacts){if(!up)setLink(a,b,true);}
            else if(up&&draw<downProb)setLink(a,b,false);
            else if(!up&&draw<upProb)setLink(a,b,true);
        }
        void offer(int id,int pick)throws Exception {
            ++sendAttempts;
            String[] ids=w.nodes[id].app.node.ids();
            if(ids.length!=0)submit(id,w.ids.get(ids[pick%ids.length]));
        }
        void environment()throws Exception {
            ++ticks;
            profile.step();
            w.currentLoss=profile.loss();
            if(c.benchmark)benchmarkEvent(5,Double.doubleToLongBits(w.currentLoss));
            double toggle=profile.toggle(),upProb=profile.up(),downProb=profile.down();
            if(c.profileCsv!=null)profileRows.add(w.now+","+profile.level+","+toggle+","+upProb+","+downProb+","+w.currentLoss);
            onlineTrials+=online;offlineTrials+=w.joined-online;
            if(c.sparseTrials){
                MeshTrials.Cursor flips=new MeshTrials.Cursor(presence,w.joined,toggle);
                for(int id;(id=flips.next())>=0;)flip(id);
            }else for(int id=0;id<w.joined;id++)if(presence.nextDouble()<toggle)flip(id);
            peakOnline=Math.max(peakOnline,online);
            if(c.sparseTrials&&!c.persistentContacts){
                double bound=Math.max(upProb,downProb);
                MeshTrials.Cursor candidates=new MeshTrials.Cursor(links,possible.size(),bound);
                for(int i;(i=candidates.next())>=0;)
                    linkTrial(possible.get(i),links.nextDouble()*bound,upProb,downProb);
            }else for(long e:possible)linkTrial(e,links.nextDouble(),upProb,downProb);
            boolean offers=!c.steady&&(c.replay==null||w.joined>=c.target)&&(!c.noBackground||w.joined<c.target);
            if(c.sparseTrials){
                if(offers){
                    MeshTrials.Cursor sends=new MeshTrials.Cursor(messages,w.joined,c.send);
                    for(int id;(id=sends.next())>=0;)offer(id,messages.nextInt(Integer.MAX_VALUE));
                }
            }else for(int id=0;id<w.joined;id++){
                double draw=messages.nextDouble();int pick=messages.nextInt(Integer.MAX_VALUE);
                if(offers&&draw<c.send)offer(id,pick);
            }
            if(c.replay!=null&&w.joined<c.target)while(replayIndex<workload.size()&&workload.get(replayIndex)[0]==w.now){
                long[] m=workload.get(replayIndex++);
                int from=(int)m[1],to=(int)m[2];
                // Replay the original selection of known contacts even if reverse discovery differs.
                if(w.invite(from,to))++replayedInvites;
                ++sendAttempts;
                submit(from,to);
                MeshRuntime.require(w.messages.get(w.messages.size()-1).sequence==m[3],"replay sequence mismatch");
            }
            w.at(w.now+c.tickMs,this::environment);
        }
        void hint(int from){
            MeshRuntime.Node a=w.nodes[from];
            int[] peers=steadyContacts[from];
            for(int i=0;i<peers.length;i++){
                MeshRuntime.Node b=w.nodes[peers[i]];
                boolean available=w.connected(a,b);
                if(c.pathHint.equals("wake")&&!available)lastProbeLive[from][i]=false;
                if(!available)continue;
                Net.Path p=a.app.net.path(b.app.me().id);
                if(c.pathHint.equals("wake")){
                    mesh.core.Node.Peer peer=a.app.peers.get(b.app.me().id);
                    int head=a.app.node.waiting(peer)?peer.ack+1:0;
                    // One immediate attempt when the current route or queue head changes,
                    // not a retry on each pump after a random packet loss.
                    if(head!=0&&(!lastProbeLive[from][i]||lastKickHead[from][i]!=head||!b.address.equals(p.direct)))
                        p.next=0;
                    lastKickHead[from][i]=head;
                    lastProbeLive[from][i]=true;
                }
                p.direct=b.address;
                p.directAt=w.now;
            }
        }
        void pumpHints()throws Exception{
            for(int i=0;i<w.joined;i++){
                final int u=i;
                if(lastProbeLive!=null&&!w.nodes[u].online)Arrays.fill(lastProbeLive[u],false);
                w.nodes[u].app.net.pump(()->hint(u));
            }
        }
        void pump()throws Exception {
            if(c.pathHint.equals("off"))w.pumpNodes();else pumpHints();
            if(!c.profile.equals("legacy")||c.oracle){
                long total=0;
                for(int i=0;i<w.joined;i++){
                    SimApp app=w.nodes[i].app;
                    PeerRelay r=app.node.relay;
                    long routes=app.net.paths.size();
                    if(r!=null){
                        routes+=r.capable.size()+r.issued.size()+
                            r.sentIntroAt.size()+r.sentIntroIds.size()+r.forwardAt.size()+r.lastRouteProof.size();
                        for(List<PeerRelay.Grant> grants:r.hints.values())routes+=grants.size();
                        for(List<String> ids:r.sentIntroIds.values())routes+=ids.size();
                        peakRelayMail=Math.max(peakRelayMail,r.mail.size());
                        long receipts=0;
                        for(Map<String,Long> copies:r.held.values())receipts+=copies.size();
                        peakRelayReceipts=Math.max(peakRelayReceipts,receipts);
                    }
                    total+=routes;
                    peakRoutingRecords=Math.max(peakRoutingRecords,routes);
                    peakContacts=Math.max(peakContacts,app.peers.size());
                }
                peakRoutingRecordsTotal=Math.max(peakRoutingRecordsTotal,total);
            }
            w.at(w.now+MeshRuntime.PUMP_MS,this::pump);
        }
        static List<Set<Integer>> contactSets(int n){
            List<Set<Integer>> sets=new ArrayList<>(n);
            for(int u=0;u<n;u++)sets.add(new TreeSet<>());
            return sets;
        }
        static void addLayers(int n,int layers,int closureLayers,Random random,List<Set<Integer>> adjacency,Set<Long> candidates){
            int[] order=new int[n];
            for(int layer=0;layer<layers;layer++){
                for(int u=0;u<n;u++)order[u]=u;
                for(int u=n-1;u>0;u--){
                    int j=random.nextInt(u+1),tmp=order[u];order[u]=order[j];order[j]=tmp;
                }
                for(int i=0;i<n;i++){
                    int a=order[i],b=order[(i+1)%n];
                    candidates.add(MeshRuntime.World.key(Math.max(a,b),Math.min(a,b)));
                    if(adjacency!=null){adjacency.get(a).add(b);adjacency.get(b).add(a);}
                    // Physical triangles: two friends of the middle node can meet
                    // each other without becoming address-book contacts.
                    if(layer<closureLayers){
                        int c=order[(i+2)%n];
                        candidates.add(MeshRuntime.World.key(Math.max(a,c),Math.min(a,c)));
                    }
                }
            }
        }
        void seedSteady()throws Exception{
            int n=c.target;
            for(int i=0;i<n;i++)w.join();
            online=peakOnline=n;
            Set<Long> candidates=new LinkedHashSet<>();
            List<Set<Integer>> inferred=contactSets(n);
            addLayers(n,c.parents,c.steadyUnderlay.equals("closure")?c.relayUnderlay:0,topology,inferred,candidates);
            steadyContacts=new int[n][];
            for(int a=0;a<n;a++){
                Set<Integer> known=inferred.get(a);
                int[] peers=steadyContacts[a]=new int[known.size()];
                int i=0;
                for(int b:known){peers[i++]=b;benchmarkEvent(6,MeshRuntime.World.key(a,b));w.invite(a,b);}
            }
            // Extra radio edges are not contacts. Every layer adds at most two per node.
            if(c.steadyUnderlay.equals("random"))addLayers(n,c.relayUnderlay,0,radio,null,candidates);
            possible.addAll(candidates);
            if(c.benchmark)for(long e:possible)benchmarkEvent(7,e);
            if(c.persistentContacts)for(long e:possible)setLink((int)(e>>>32),(int)e,true);
        }
        void nextOffer(MeshLoad load,int node,MeshTrials.Cursor trials){
            int slot=trials.next();
            if(slot<0)return;
            w.at(measureStartMs+(long)slot*c.tickMs,()->{
                int[] peers=steadyContacts[node];
                int dst=peers[load.contact(node,slot,peers.length)];
                ++sendAttempts;++steadyOfferCount[node];
                submit(node,dst);
                nextOffer(load,node,trials);
            });
        }
        void runSteady()throws Exception{
            seedSteady();
            if(c.pathHint.equals("wake")){
                lastKickHead=new int[w.joined][];lastProbeLive=new boolean[w.joined][];
                for(int u=0;u<w.joined;u++){
                    int d=steadyContacts[u].length;
                    lastKickHead[u]=new int[d];lastProbeLive[u]=new boolean[d];
                }
            }
            steadyOfferCount=new long[w.joined];steadyWireBefore=new long[w.joined];
            w.at(w.now+c.tickMs,this::environment);
            w.at(w.now+MeshRuntime.PUMP_MS,this::pump);
            measureStartMs=w.now+c.warmupMs;
            measureEndMs=measureStartMs+c.measureMs;
            if(c.warmupMs>0)w.runTo(measureStartMs-1); // Exclude the first offer boundary.
            if(c.benchmark){benchBytesBefore=new long[w.joined];benchCallsBefore=new long[w.joined];}
            for(int u=0;u<w.joined;u++){
                steadyWireBefore[u]=w.nodes[u].wireBytes;
                if(c.benchmark){
                    benchBytesBefore[u]=w.nodes[u].udpPayloadBytes;
                    benchCallsBefore[u]=w.nodes[u].udpCalls;
                }
            }
            MeshLoad load=new MeshLoad((c.measureMs-1)/c.tickMs+1,c.send,c.seed);
            for(int u=0;u<w.joined;u++)nextOffer(load,u,load.offers(u));
            w.runTo(measureEndMs-1);
            growthEnd=measureEndMs;cohortSize=w.messages.size();offlineAtGrowth=offlineSends;attemptsAtGrowth=sendAttempts;
            w.runTo(measureEndMs+c.observationMs);
        }
        void run()throws Exception {
            if(c.steady){runSteady();return;}
            nextBirth();
            w.at(w.now+c.tickMs,this::environment);
            w.at(w.now+MeshRuntime.PUMP_MS,this::pump);
            while(w.joined<c.target)w.next();
            growthEnd=w.now;cohortSize=w.messages.size();offlineAtGrowth=offlineSends;attemptsAtGrowth=sendAttempts;
            MeshRuntime.require(c.replay==null||replayIndex==workload.size(),"unused replay rows");
            if(c.observationMs>0)w.runTo(growthEnd+c.observationMs);
        }
        Score score(MeshRuntime.Message m){
            return new Score(m,contacts.first(m.from,m.to,m.sent,w.now,c.latencyMin),w.now,c.deadlineMs);
        }
        void report(){
            int delivered=0,confirmed=0,eligible=0,deadlineDelivered=0,deadlineConfirmed=0;
            int noContact=0,censored=0,contactEligible=0,contactDelivered=0,contactConfirmed=0,viaPeer=0,viaPeer30=0;
            Oracle oracle=c.oracle?new Oracle(contacts,w.joined,c.latencyMin):null;
            int feasible=0,feasibleDelivered=0,feasibleConfirmed=0,oracleEvaluated=0;
            int remaining=cohortSize, budget=c.oracleMaxQueries==0?cohortSize:Math.min(cohortSize,c.oracleMaxQueries);
            Random selection=new Random(c.seed^0x51ed270bd931ab59L);
            List<Long> arrivalGap=new ArrayList<>();
            for(MeshRuntime.Message m:w.messages.subList(0,cohortSize)){
                boolean sampled=oracle!=null&&(budget==remaining||budget>0&&selection.nextInt(remaining)<budget);
                remaining--;if(sampled)budget--;
                MeshRuntime.require(m.sent<=w.now&&m.delivered<=w.now&&m.confirmed<=w.now,"event after cutoff");
                MeshRuntime.require(m.confirmed<0||(m.delivered>=0&&m.confirmed>=m.delivered),"invalid confirmation");
                if(m.delivered>=0)++delivered;
                if(m.deliveredViaPeer){
                    ++viaPeer;if(m.delivered-m.sent<=c.deadlineMs)++viaPeer30;
                }
                if(m.confirmed>=0)++confirmed;
                Score s=score(m);
                MeshRuntime.require(m.delivered<0||m.deliveredViaPeer||s.first>=0&&s.first<=m.delivered,"delivery without physical contact");
                if(s.first<0)++noContact;
                else if(!s.eligible)++censored;
                else {
                    ++contactEligible;
                    if(s.delivered)++contactDelivered;
                    if(s.confirmed)++contactConfirmed;
                }
                if(w.now-m.sent<c.deadlineMs)continue;
                ++eligible;
                if(sampled){
                    ++oracleEvaluated;
                    long lower=oracle.earliest(m.from,m.to,m.sent,m.sent+c.deadlineMs);
                    if(lower>=0){
                        ++feasible;
                        if(m.delivered>=0&&m.delivered-m.sent<=c.deadlineMs){
                            ++feasibleDelivered;arrivalGap.add(m.delivered-lower);
                        }
                        if(m.confirmed>=0&&m.confirmed-m.sent<=c.deadlineMs)++feasibleConfirmed;
                    }
                }
                if(m.delivered>=0&&m.delivered-m.sent<=c.deadlineMs)++deadlineDelivered;
                if(m.confirmed>=0&&m.confirmed-m.sent<=c.deadlineMs)++deadlineConfirmed;
            }
            System.out.println("seed,target,joined,stop_ms,arrival_rate_per_sec,tick_ms,ticks,toggle_p,link_up_p,link_down_p,send_p,loss,latency_min_ms,latency_max_ms,parents,online_at_stop,offline_at_stop,peak_online,candidate_edges,active_edges_at_stop,online_trials,offline_trials,went_offline,came_online,links_added,links_dropped,links_removed_by_offline,send_attempts,sent,sent_while_offline,delivered_at_stop,confirmed_at_stop,deadline_ms,contact_eligible,contact_censored,no_contact_by_stop,delivered_from_contact,confirmed_from_contact,send_eligible,send_censored,delivered_from_send,confirmed_from_send,datagram_attempts,random_lost,stale_endpoint,inflight_dropped,queued_events_at_stop,growth_end_ms,background_messages,link_model,replayed_invites,relay_policy,relay_underlay,via_peer,via_peer_by_deadline,wire_bytes,offered_bytes,profile,oracle_feasible,oracle_delivered_by_deadline,oracle_confirmed_by_deadline,p95_gap_ms_among_delivered,peak_routes_per_node,peak_routes_total,peak_contacts_per_node,peak_relay_mail_per_node,peak_relay_receipts_per_node,trial_scheduler,oracle_evaluated,population,measurement_ms,mean_offers_per_node,p95_offers_per_node,max_offers_per_node,measurement_and_drain_wire_bytes,measurement_and_drain_p95_wire_bytes_per_node,measurement_and_drain_max_wire_bytes_per_node,path_hint,relay_grants_per_advertisement,steady_underlay");
            Collections.sort(arrivalGap);
            long p95=arrivalGap.isEmpty()?-1:arrivalGap.get((int)Math.ceil(arrivalGap.size()*.95)-1);
            long wire=0;
            long offersP95=-1,offersMax=-1,bytesP95=-1,bytesMax=-1;
            if(c.steady){
                long[] nodeBytes=new long[w.joined];
                for(int u=0;u<w.joined;u++){
                    nodeBytes[u]=w.nodes[u].wireBytes-steadyWireBefore[u];wire+=nodeBytes[u];
                }
                long[] sortedOffers=steadyOfferCount.clone();Arrays.sort(sortedOffers);Arrays.sort(nodeBytes);
                int rank=(int)Math.ceil(w.joined*.95)-1;
                offersP95=sortedOffers[rank];offersMax=sortedOffers[w.joined-1];
                bytesP95=nodeBytes[rank];bytesMax=nodeBytes[w.joined-1];
            }
            Object[] row={c.seed,c.target,w.joined,w.now-1,c.arrivalRate,c.tickMs,ticks,c.toggle,c.linkUp,c.linkDown,c.send,c.loss,c.latencyMin,c.latencyMax,c.parents,
                online,w.joined-online,peakOnline,possible.size(),activeLinks,onlineTrials,offlineTrials,off,on,linkUp,linkDown,linkRemovedOffline,
                attemptsAtGrowth,cohortSize,offlineAtGrowth,delivered,confirmed,c.deadlineMs,contactEligible,censored,noContact,contactDelivered,contactConfirmed,eligible,cohortSize-eligible,deadlineDelivered,deadlineConfirmed,
                w.transmitted,w.lost,w.staleAddress,w.inFlightDrop,w.queue.size(),growthEnd-1,w.messages.size()-cohortSize,c.persistentContacts?"known":"flapping",replayedInvites,c.relayPolicy,c.relayUnderlay,viaPeer,viaPeer30,w.wireBytes,w.offeredBytes,c.profile,c.oracle?feasible:-1,c.oracle?feasibleDelivered:-1,c.oracle?feasibleConfirmed:-1,p95,
                peakRoutingRecords,peakRoutingRecordsTotal,peakContacts,peakRelayMail,peakRelayReceipts,c.sparseTrials?"sparse":"dense",oracleEvaluated,c.steady?"steady":"growth",
                c.steady?c.measureMs:-1,c.steady?cohortSize/(double)w.joined:-1,offersP95,offersMax,c.steady?wire:-1,bytesP95,bytesMax,c.pathHint,w.peerRelays?c.relayCopies:0,c.steady?c.steadyUnderlay:""};
            StringJoiner csv=new StringJoiner(",");for(Object value:row)csv.add(value.toString());
            System.out.println(csv);
        }
        void reportMessages(Path path)throws IOException {
            try(BufferedWriter writer=Files.newBufferedWriter(path)){
                writer.write("from,to,sequence,sent_ms,first_contact_ms,delivered_ms,confirmed_ms,contact_result,via_peer,direct_possible_by_deadline,temporal_possible_by_deadline\n");
                Oracle oracle=c.oracle?new Oracle(contacts,w.joined,c.latencyMin):null;
                for(MeshRuntime.Message m:w.messages.subList(0,cohortSize)){
                    Score s=score(m);
                    String result=s.first<0?"no_contact":!s.eligible?"censored":s.delivered?"delivered":"miss";
                    long end=m.sent+c.deadlineMs;
                    String direct=w.now<end?"":Boolean.toString(contacts.first(m.from,m.to,m.sent,end,c.latencyMin)>=0);
                    String temporal=w.now<end||oracle==null||c.oracleMaxQueries!=0?"":
                        Boolean.toString(oracle.earliest(m.from,m.to,m.sent,end)>=0);
                    writer.write(m.from+","+m.to+","+m.sequence+","+m.sent+","+s.first+","+m.delivered+","+m.confirmed+","+result+","+m.deliveredViaPeer+","+direct+","+temporal+"\n");
                }
            }
        }
    }

    static void selfTest()throws Exception {
        Config steady=new Config();
        steady.steady=true;steady.target=8;steady.parents=2;steady.relayUnderlay=1;
        steady.send=1;steady.warmupMs=100;steady.tickMs=100;steady.measureMs=350;
        steady.deadlineMs=100;steady.observationMs=100;
        try(MeshRuntime.World w=new MeshRuntime.World(8,42,0,20,20)){
            Growth g=new Growth(steady,w);g.run();
            MeshRuntime.require(g.cohortSize==32&&g.sendAttempts==32&&w.messages.size()==32,"exactly four offers per node");
            int[] degree=new int[w.joined];
            for(long e:g.possible){degree[(int)(e>>>32)]++;degree[(int)e]++;}
            for(int u=0;u<w.joined;u++){
                MeshRuntime.require(g.steadyOfferCount[u]==4,"sender quota independent of graph");
                MeshRuntime.require(degree[u]<=6&&g.steadyContacts[u].length<=4,"bounded physical/social degree");
            }
            for(MeshRuntime.Message m:w.messages){
                MeshRuntime.require(m.sent>=g.measureStartMs&&m.sent<g.measureEndMs,"offers only in measurement window");
                MeshRuntime.require(Arrays.binarySearch(g.steadyContacts[m.from],m.to)>=0,"send only to fixed known contacts");
            }
        }
        System.out.println("PASS fixed population, fixed offers per sender, contact boundary and no warm-up/drain offers");
        Config hintCase=new Config();hintCase.steady=true;hintCase.target=3;hintCase.parents=1;hintCase.pathHint="current";
        try(MeshRuntime.World w=new MeshRuntime.World(3,42,0,20,20)){
            Growth g=new Growth(hintCase,w);g.seedSteady();g.pumpHints();
            int peer=g.steadyContacts[0][0];
            Net.Path path=w.nodes[0].app.net.paths.get(w.nodes[peer].app.me().id);
            MeshRuntime.require(path.direct==null,"no address hint on disconnected edge");
            w.now=3000;g.setLink(0,peer,true);MeshRuntime.Message sent=w.message(0,peer);
            g.pumpHints();
            MeshRuntime.require(path.direct.equals(w.nodes[peer].address)&&sent.delivered<0,"hint alone is not delivery");
            w.runTo(3020);
            MeshRuntime.require(sent.delivered==3020,"actual payload over the physical link");
            g.setLink(0,peer,false);w.online(peer,false);w.online(peer,true);
            g.pumpHints();
            MeshRuntime.require(!path.direct.equals(w.nodes[peer].address),"no preknowledge of new path while disconnected");
            g.setLink(0,peer,true);g.pumpHints();
            MeshRuntime.require(path.direct.equals(w.nodes[peer].address),"fresh address on the next usable direct link");
        }
        System.out.println("PASS current-path hint observes a real link, current address and transport latency");
        ContactLog windows=new ContactLog();
        windows.change(0,1,true,10);windows.change(0,1,false,25);
        windows.change(1,2,true,45);windows.change(1,2,false,60);
        Oracle oracle=new Oracle(windows,3,5);
        MeshRuntime.require(oracle.earliest(0,2,1,50)==50,"store and forward across disjoint contact windows");
        MeshRuntime.require(oracle.earliest(2,0,1,60)==-1,"order of contacts matters");
        MeshRuntime.require(oracle.earliest(0,2,1,49)==-1,"deadline boundary");
        Config drift=new Config();drift.profile="drift";
        Profile pa=new Profile(drift),pb=new Profile(drift);
        double max=0;
        for(int i=0;i<200;i++){
            pa.step();pb.step();
            MeshRuntime.require(pa.level==pb.level&&pa.level>=0&&pa.level<=1,"reproducible bounded profile");
            max=Math.max(max,pa.level);
        }
        MeshRuntime.require(max>.5,"profile reaches stressed periods");
        System.out.println("PASS temporal reachability, deadline boundaries and reproducible profiles");
        Config c=new Config();c.target=20;c.arrivalRate=10;c.tickMs=100;c.toggle=1;c.send=0;c.observationMs=0;c.persistentContacts=false;
        try(MeshRuntime.World w=new MeshRuntime.World(c.target,c.seed,0,20,20)){
            w.pairedPackets=!c.profile.equals("legacy");
            Growth g=new Growth(c,w);g.run();
            MeshRuntime.require(w.joined==20&&!w.queue.isEmpty(),"stop at the twentieth arrival");
            MeshRuntime.require(g.onlineTrials==g.off&&g.offlineTrials==g.on&&g.off>0&&g.on>0,"same toggle probability in both directions");
            MeshRuntime.require(g.online==w.joined-g.off+g.on,"presence accounting");
            MeshRuntime.require(g.possible.size()==37&&w.messages.isEmpty(),"growth graph and disabled sends");
            MeshRuntime.require(g.activeLinks==g.linkUp-g.linkDown-g.linkRemovedOffline,"link accounting");
            // Prove the measurement did not advance to future scheduled callbacks.
            MeshRuntime.require(w.queue.peek().time>=w.now,"scheduled work left at cutoff");
        }
        System.out.println("PASS incremental creation, symmetric transitions, edge accounting, exact arrival cutoff");
        Config known=new Config();
        known.target=25;known.arrivalRate=50;known.toggle=.12;known.send=0;
        known.persistentContacts=true;known.observationMs=3000;
        try(MeshRuntime.World w=new MeshRuntime.World(known.target,known.seed,0,20,20)){
            Growth g=new Growth(known,w);g.run();
            MeshRuntime.require(w.joined==25&&w.now-g.growthEnd==3000,"post-growth observation with fixed population");
            for(long e:g.possible){
                int a=(int)(e>>>32),b=(int)e;
                MeshRuntime.require(w.links[a].get(b)==(w.nodes[a].online&&w.nodes[b].online),
                    "known direct edges follow endpoint presence");
            }
        }
        System.out.println("PASS continuing observation and restoring all online known links");
        ContactLog log=new ContactLog();
        log.change(0,1,true,100);
        log.change(1,0,false,110);
        log.change(1,0,true,500);
        MeshRuntime.require(log.first(0,1,1,1000,20)==500,"ignore a link shorter than one packet");
        MeshRuntime.require(log.first(1,0,510,1000,20)==510,"already connected at send");
        MeshRuntime.require(log.first(0,1,1,510,20)==-1,"cutoff before minimum overlap");
        MeshRuntime.require(log.first(0,2,1,1000,20)==-1,"never connected");
        MeshRuntime.Message m=new MeshRuntime.Message(0,1,1,1,true,true);m.delivered=550;m.confirmed=570;
        Score shortWindow=new Score(m,500,570,100), fullWindow=new Score(m,500,600,100);
        MeshRuntime.require(!shortWindow.eligible&&fullWindow.delivered&&fullWindow.confirmed,"contact-relative deadline and censoring");
        m.delivered=601;
        MeshRuntime.require(!new Score(m,500,700,100).delivered,"late delivery is a miss");
        System.out.println("PASS first usable contact, no contact, active contact at send, censoring, late delivery");
    }

    public static void main(String[] args)throws Exception {
        if(args.length==1&&args[0].equals("--self-test")){selfTest();return;}
        Config c=new Config();
        for(int i=0;i<args.length;i+=2){
            String key=args[i];
            if(key.equals("--help")){
                System.out.println("--target N --arrival-rate nodes/sec --toggle P --tick-ms N --parents N\n"+
                    "--population growth|steady --warmup-ms N --measure-ms N\n"+
                    "--link-up P --link-down P --send P --loss P --latency-min-ms N --latency-max-ms N\n"+
                    "--deadline-ms N --observe-ms N --link-model flapping|known --seed N\n"+
                    "--messages-csv FILE --replay-csv FILE --self-test\n"+
                    "--profile legacy|fixed|drift --profile-csv FILE --oracle true|false --oracle-max-queries N --trial-scheduler dense|sparse\n"+
                    "--relay off|eager|paced|compact|packed --relay-copies 1|2 --relay-underlay N --direct-grace-ms N --background true|false\n"+
                    "--steady-underlay random|closure --path-hint off|current|wake (steady only, diagnostic only)");
                return;
            }
            if(i+1==args.length)throw new IllegalArgumentException("Missing value for "+key);
            String v=args[i+1];
            switch(key){
                case "--population":
                    if(!Arrays.asList("growth","steady").contains(v))throw new IllegalArgumentException("Invalid population mode");
                    c.steady=v.equals("steady");break;
                case "--warmup-ms":c.warmupMs=Integer.parseInt(v);break;
                case "--measure-ms":c.measureMs=Integer.parseInt(v);break;
                case "--target":c.target=Integer.parseInt(v);break;
                case "--arrival-rate":c.arrivalRate=Double.parseDouble(v);break;
                case "--toggle":c.toggle=MeshRuntime.probability(v);break;
                case "--tick-ms":c.tickMs=Integer.parseInt(v);break;
                case "--parents":c.parents=Integer.parseInt(v);break;
                case "--link-up":c.linkUp=MeshRuntime.probability(v);break;
                case "--link-down":c.linkDown=MeshRuntime.probability(v);break;
                case "--send":c.send=MeshRuntime.probability(v);break;
                case "--loss":c.loss=MeshRuntime.probability(v);break;
                case "--latency-min-ms":c.latencyMin=Integer.parseInt(v);break;
                case "--latency-max-ms":c.latencyMax=Integer.parseInt(v);break;
                case "--observe-ms":c.observationMs=Integer.parseInt(v);break;
                case "--link-model":
                    if(!v.equals("known")&&!v.equals("flapping"))throw new IllegalArgumentException("Unknown link model "+v);
                    c.persistentContacts=v.equals("known");break;
                case "--relay":if(!Arrays.asList("off","eager","paced","compact","packed").contains(v))throw new IllegalArgumentException("Invalid relay policy");c.relayPolicy=v;break;
                case "--steady-underlay":
                    if(!Arrays.asList("random","closure").contains(v))throw new IllegalArgumentException("Invalid steady underlay");
                    c.steadyUnderlay=v;break;
                case "--path-hint":
                    if(!Arrays.asList("off","current","wake").contains(v))throw new IllegalArgumentException("Invalid path hint");
                    c.pathHint=v;break;
                case "--relay-copies":c.relayCopies=Integer.parseInt(v);break;
                case "--relay-underlay":c.relayUnderlay=Integer.parseInt(v);break;
                case "--direct-grace-ms":c.graceMs=Integer.parseInt(v);break;
                case "--background":
                    if(!v.equals("true")&&!v.equals("false"))throw new IllegalArgumentException("Expected true or false");
                    c.noBackground=!Boolean.parseBoolean(v);break;
                case "--profile":
                    if(!Arrays.asList("legacy","fixed","drift").contains(v))throw new IllegalArgumentException("Invalid profile");
                    c.profile=v;break;
                case "--trial-scheduler":
                    if(!Arrays.asList("dense","sparse").contains(v))throw new IllegalArgumentException("Invalid trial scheduler");
                    c.sparseTrials=v.equals("sparse");break;
                case "--profile-csv":c.profileCsv=Paths.get(v);break;
                case "--oracle":
                    if(!v.equals("true")&&!v.equals("false"))throw new IllegalArgumentException("Expected true or false");
                    c.oracle=Boolean.parseBoolean(v);break;
                case "--oracle-max-queries":c.oracleMaxQueries=Integer.parseInt(v);break;
                case "--replay-csv":c.replay=Paths.get(v);break;
                case "--deadline-ms":c.deadlineMs=Integer.parseInt(v);break;
                case "--seed":c.seed=Long.parseLong(v);break;
                case "--messages-csv":c.messages=Paths.get(v);break;
                default:throw new IllegalArgumentException("Unknown option "+key);
            }
        }
        if(c.target<1||c.target>2000||!Double.isFinite(c.arrivalRate)||c.arrivalRate<1||c.arrivalRate>1000||
           c.tickMs<20||c.tickMs>100000||c.parents<0||c.parents>20||c.latencyMin<1||
           c.latencyMax<c.latencyMin||c.latencyMax>100000||c.deadlineMs<1||c.observationMs<0||c.observationMs>300000||c.relayUnderlay<0||c.relayUnderlay>5||c.graceMs<0||c.graceMs>60000||c.oracleMaxQueries<0||c.relayCopies<1||c.relayCopies>PeerRelay.COPIES||!c.steady&&!c.pathHint.equals("off"))
            throw new IllegalArgumentException("Invalid growth configuration");
        if(c.steady&&(c.target<3||c.parents<1||c.warmupMs<0||c.warmupMs>300000||c.measureMs<1||
           c.measureMs>300000||c.observationMs<c.deadlineMs||c.replay!=null||c.steadyUnderlay.equals("closure")&&c.relayUnderlay>c.parents))
            throw new IllegalArgumentException("Steady runs require at least three nodes, known contacts, a fixed window and observation >= deadline; do not pass replay CSV.");
        try(MeshRuntime.World w=new MeshRuntime.World(c.target,c.seed,c.loss,c.latencyMin,c.latencyMax)){
            w.peerRelays=!c.relayPolicy.equals("off");w.packedRelays=c.relayPolicy.equals("packed");w.compactRelays=c.relayPolicy.equals("compact");w.pacedRelays=w.compactRelays||c.relayPolicy.equals("paced");
            w.directGraceMs=w.pacedRelays?c.graceMs:0;
            w.advertisedCopies=c.relayCopies;
            w.pairedPackets=!c.profile.equals("legacy");
            Growth g=new Growth(c,w);g.run();g.report();
            if(c.messages!=null)g.reportMessages(c.messages);
            if(c.profileCsv!=null){
                g.profileRows.add(0,"time_ms,stress,toggle_p,link_up_p,link_down_p,loss");
                Files.write(c.profileCsv,g.profileRows);
            }
        }
    }
}
