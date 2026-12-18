package mesh.direct;

import java.io.*;
import java.nio.file.*;
import java.util.*;

/** Drives the same virtual UDP adapters and actual Mesh applications as MeshRuntime. */
public final class MeshGrowth {
    static final class Config {
        int target=1000,parents=2,tickMs=500,deadlineMs=30000,observationMs=60000,latencyMin=20,latencyMax=80;
        long seed=42;
        double arrivalRate=60,toggle=.04,linkUp=.35,linkDown=.15,send=.10,loss=.20;
        Path messages,replay;
        boolean persistentContacts, noBackground;
        int relayUnderlay, graceMs=2500;
        String relayPolicy="off";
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
            List<Window> history=pairs.get(key(a,b));
            if(history==null)return -1;
            int lo=0,hi=history.size();
            while(lo<hi){
                int mid=(lo+hi)/2;
                long end=history.get(mid).end;
                if(end>=0&&end<sent+minPacketMs)lo=mid+1;else hi=mid;
            }
            for(int i=lo;i<history.size();i++){
                Window x=history.get(i);
                long start=Math.max(sent,x.start),end=x.end<0?cutoff:x.end;
                if(end-start>=minPacketMs)return start;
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
        final ContactLog contacts=new ContactLog();
        long onlineTrials,offlineTrials,off,on,linkUp,linkDown,linkRemovedOffline,sendAttempts,offlineSends,ticks;
        int online,peakOnline,activeLinks,cohortSize,replayIndex,replayedInvites;
        long growthEnd,offlineAtGrowth,attemptsAtGrowth;
        final List<long[]> workload=new ArrayList<>(); // time, source, destination, sequence

        Growth(Config c,MeshRuntime.World w)throws IOException{
            this.c=c;this.w=w;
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
        void setLink(int a,int b,boolean up){
            w.setLink(a,b,up);contacts.change(a,b,up,w.now);
            if(up){++linkUp;++activeLinks;}else{++linkDown;--activeLinks;}
        }
        void submit(int from,int to)throws Exception {
            w.message(from,to);
            if(!w.nodes[from].online)++offlineSends;
        }
        void environment()throws Exception {
            ++ticks;
            for(int id=0;id<w.joined;id++){
                MeshRuntime.Node n=w.nodes[id];
                boolean wasOnline=n.online;
                if(wasOnline)++onlineTrials;else ++offlineTrials;
                // Same per-tick transition probability, regardless of state.
                if(presence.nextDouble()>=c.toggle)continue;
                if(wasOnline){
                    ++off;--online;
                    int removed=w.links[id].cardinality();
                    activeLinks-=removed;linkRemovedOffline+=removed;
                    for(int j:w.links[id].neighbors)
                        contacts.change(id,j,false,w.now);
                }else{++on;++online;}
                w.online(id,!wasOnline);
            }
            peakOnline=Math.max(peakOnline,online);
            for(long e:possible){
                int a=(int)(e>>>32),b=(int)e;
                double draw=links.nextDouble();
                if(!w.nodes[a].online||!w.nodes[b].online)continue;
                boolean up=w.links[a].get(b);
                if(c.persistentContacts){if(!up)setLink(a,b,true);}
                else if(up&&draw<c.linkDown)setLink(a,b,false);
                else if(!up&&draw<c.linkUp)setLink(a,b,true);
            }
            for(int id=0;id<w.joined;id++){
                double draw=messages.nextDouble();int pick=messages.nextInt(Integer.MAX_VALUE);
                if(draw>=c.send||c.replay!=null&&w.joined<c.target||c.noBackground&&w.joined>=c.target)continue;
                ++sendAttempts;
                String[] ids=w.nodes[id].app.ids();
                if(ids.length==0)continue;
                submit(id,w.ids.get(ids[pick%ids.length]));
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
        void pump()throws Exception {w.pumpNodes();w.at(w.now+MeshRuntime.PUMP_MS,this::pump);}
        void run()throws Exception {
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
            for(MeshRuntime.Message m:w.messages.subList(0,cohortSize)){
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
                if(m.delivered>=0&&m.delivered-m.sent<=c.deadlineMs)++deadlineDelivered;
                if(m.confirmed>=0&&m.confirmed-m.sent<=c.deadlineMs)++deadlineConfirmed;
            }
            System.out.println("seed,target,joined,stop_ms,arrival_rate_per_sec,tick_ms,ticks,toggle_p,link_up_p,link_down_p,send_p,loss,latency_min_ms,latency_max_ms,parents,online_at_stop,offline_at_stop,peak_online,candidate_edges,active_edges_at_stop,online_trials,offline_trials,went_offline,came_online,links_added,links_dropped,links_removed_by_offline,send_attempts,sent,sent_while_offline,delivered_at_stop,confirmed_at_stop,deadline_ms,contact_eligible,contact_censored,no_contact_by_stop,delivered_from_contact,confirmed_from_contact,send_eligible,send_censored,delivered_from_send,confirmed_from_send,datagram_attempts,random_lost,stale_endpoint,inflight_dropped,queued_events_at_stop,growth_end_ms,background_messages,link_model,replayed_invites,relay_policy,relay_underlay,via_peer,via_peer_by_deadline,wire_bytes,offered_bytes");
            Object[] row={c.seed,c.target,w.joined,w.now-1,c.arrivalRate,c.tickMs,ticks,c.toggle,c.linkUp,c.linkDown,c.send,c.loss,c.latencyMin,c.latencyMax,c.parents,
                online,w.joined-online,peakOnline,possible.size(),activeLinks,onlineTrials,offlineTrials,off,on,linkUp,linkDown,linkRemovedOffline,
                attemptsAtGrowth,cohortSize,offlineAtGrowth,delivered,confirmed,c.deadlineMs,contactEligible,censored,noContact,contactDelivered,contactConfirmed,eligible,cohortSize-eligible,deadlineDelivered,deadlineConfirmed,
                w.transmitted,w.lost,w.staleAddress,w.inFlightDrop,w.queue.size(),growthEnd-1,w.messages.size()-cohortSize,c.persistentContacts?"known":"flapping",replayedInvites,c.relayPolicy,c.relayUnderlay,viaPeer,viaPeer30,w.wireBytes,w.offeredBytes};
            StringJoiner csv=new StringJoiner(",");for(Object value:row)csv.add(value.toString());
            System.out.println(csv);
        }
        void reportMessages(Path path)throws IOException {
            try(BufferedWriter writer=Files.newBufferedWriter(path)){
                writer.write("from,to,sequence,sent_ms,first_contact_ms,delivered_ms,confirmed_ms,contact_result,via_peer\n");
                for(MeshRuntime.Message m:w.messages.subList(0,cohortSize)){
                    Score s=score(m);
                    String result=s.first<0?"no_contact":!s.eligible?"censored":s.delivered?"delivered":"miss";
                    writer.write(m.from+","+m.to+","+m.sequence+","+m.sent+","+s.first+","+m.delivered+","+m.confirmed+","+result+","+m.deliveredViaPeer+"\n");
                }
            }
        }
    }

    static void selfTest()throws Exception {
        Config c=new Config();c.target=20;c.arrivalRate=10;c.tickMs=100;c.toggle=1;c.send=0;c.observationMs=0;c.persistentContacts=false;
        try(MeshRuntime.World w=new MeshRuntime.World(c.target,c.seed,0,20,20)){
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
        MeshRuntime.Message m=new MeshRuntime.Message(0,1,1,1);m.delivered=550;m.confirmed=570;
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
                    "--link-up P --link-down P --send P --loss P --latency-min-ms N --latency-max-ms N\n"+
                    "--deadline-ms N --observe-ms N --link-model flapping|known --seed N\n"+
                    "--messages-csv FILE --replay-csv FILE --self-test\n"+
                    "--relay off|eager|paced|compact|packed --relay-underlay N --direct-grace-ms N --background true|false");
                return;
            }
            if(i+1==args.length)throw new IllegalArgumentException("Missing value for "+key);
            String v=args[i+1];
            switch(key){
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
                case "--relay-underlay":c.relayUnderlay=Integer.parseInt(v);break;
                case "--direct-grace-ms":c.graceMs=Integer.parseInt(v);break;
                case "--background":
                    if(!v.equals("true")&&!v.equals("false"))throw new IllegalArgumentException("Expected true or false");
                    c.noBackground=!Boolean.parseBoolean(v);break;
                case "--replay-csv":c.replay=Paths.get(v);break;
                case "--deadline-ms":c.deadlineMs=Integer.parseInt(v);break;
                case "--seed":c.seed=Long.parseLong(v);break;
                case "--messages-csv":c.messages=Paths.get(v);break;
                default:throw new IllegalArgumentException("Unknown option "+key);
            }
        }
        if(c.target<1||c.target>2000||!Double.isFinite(c.arrivalRate)||c.arrivalRate<1||c.arrivalRate>1000||
           c.tickMs<20||c.tickMs>100000||c.parents<0||c.parents>20||c.latencyMin<1||
           c.latencyMax<c.latencyMin||c.latencyMax>100000||c.deadlineMs<1||c.observationMs<0||c.observationMs>300000||c.relayUnderlay<0||c.relayUnderlay>5||c.graceMs<0||c.graceMs>60000)
            throw new IllegalArgumentException("Invalid growth configuration");
        try(MeshRuntime.World w=new MeshRuntime.World(c.target,c.seed,c.loss,c.latencyMin,c.latencyMax)){
            w.peerRelays=!c.relayPolicy.equals("off");w.packedRelays=c.relayPolicy.equals("packed");w.compactRelays=c.relayPolicy.equals("compact");w.pacedRelays=w.compactRelays||c.relayPolicy.equals("paced");
            w.directGraceMs=w.pacedRelays?c.graceMs:0;
            Growth g=new Growth(c,w);g.run();g.report();
            if(c.messages!=null)g.reportMessages(c.messages);
        }
    }
}
