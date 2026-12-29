package mesh.core;

import java.util.Arrays;
import java.util.LinkedHashSet;
import java.util.Locale;
import java.util.Set;

import static mesh.core.MeshRuntime.require;

/** Paired scorecard for the actual client core. No environment information is fed into routing. */
public final class MeshBenchmark {
    private static final boolean CONTACTS="1".equals(System.getenv("MESH_SCORE_CONTACTS"));
    private static final long SHORT=1000, LIVE=5000, RECOVERY=30000;
    private static final String BASELINE="field-main";
    private static final String[] POLICIES={BASELINE,"standard-main","packed-1","packed-2"};
    private static final String[] SCENARIOS={"stable","churn"};
    private static final String HEADER="scenario,seed,nodes,measure_ms,send_p,algorithm,workload_fingerprint,environment_fingerprint,"
        +"delivery_1s,delivery_5s,delivery_30s,ack_5s,ack_30s,delivery_5s_both_online_at_send,"
        +"delivery_30s_endpoint_offline_at_send,udp_payload_B_per_offer,udp_calls_per_offer,"
        +"p95_udp_payload_B_per_node_min,peak_routing_records_per_node,peak_mail_entries_per_node,"
        +"delta_delivery_5s_vs_field_main,delta_delivery_30s_vs_field_main,delta_udp_payload_B_per_offer_vs_field_main";

    static final class Quality {
        long count,d1,d5,d30,a5,a30,warm,warm5,cold,cold30,hash;
        static boolean hit(long sent,long seen,long deadline){
            return seen>=sent&&seen-sent<=deadline;
        }
        void add(MeshRuntime.Message m,long cutoff){
            require(cutoff-m.sent>=RECOVERY,"message does not have a full observation window");
            require(m.delivered<0||m.delivered>=m.sent&&m.delivered<=cutoff,"invalid receiver save time");
            require(m.confirmed<0||m.delivered>=0&&m.confirmed>=m.delivered&&m.confirmed<=cutoff,
                "invalid end-to-end ACK time");
            count++;
            boolean both=m.senderOnline&&m.recipientOnline;
            hash=MeshRuntime.World.mix(hash^MeshRuntime.World.mix(m.sent)^MeshRuntime.World.key(m.from,m.to));
            hash=MeshRuntime.World.mix(hash^((long)m.sequence<<2)^(m.senderOnline?1:0)^(m.recipientOnline?2:0));
            if(hit(m.sent,m.delivered,SHORT))d1++;
            if(hit(m.sent,m.delivered,LIVE))d5++;
            if(hit(m.sent,m.delivered,RECOVERY))d30++;
            if(hit(m.sent,m.confirmed,LIVE))a5++;
            if(hit(m.sent,m.confirmed,RECOVERY))a30++;
            if(both){warm++;if(hit(m.sent,m.delivered,LIVE))warm5++;}
            else{cold++;if(hit(m.sent,m.delivered,RECOVERY))cold30++;}
        }
    }

    static final class Score {
        final Quality q=new Quality();
        final long[] missedDirect=new long[2], missedNoDirect=new long[2], direct=new long[2];
        final long[] firstSum=new long[2], feasible=new long[2];
        void observe(MeshRuntime.Message m,MeshGrowth.ContactLog contacts,MeshGrowth.Oracle oracle,int packetMs){
            for(int i=0;i<2;i++){
                long d=i==0?LIVE:RECOVERY;
                long first=contacts.first(m.from,m.to,m.sent,m.sent+d,packetMs);
                if(oracle.earliest(m.from,m.to,m.sent,m.sent+d)>=0)feasible[i]++;
                if(first>=m.sent){direct[i]++;firstSum[i]+=first-m.sent;}
                if(!Quality.hit(m.sent,m.delivered,d)){
                    if(first>=m.sent)missedDirect[i]++;else missedNoDirect[i]++;
                }
            }
        }
        String contacts(){
            if(!CONTACTS)return "";
            StringBuilder result=new StringBuilder();
            for(int i=0;i<2;i++){
                long saved=i==0?q.d5:q.d30;
                require(saved+missedDirect[i]+missedNoDirect[i]==q.count,"complete miss partition");
                result.append(',').append(value(fraction(direct[i],q.count)));
                result.append(',').append(value(fraction(missedDirect[i],q.count)));
                result.append(',').append(value(fraction(missedNoDirect[i],q.count)));
                result.append(',').append(value(fraction(firstSum[i],direct[i])));
                result.append(',').append(value(fraction(feasible[i],q.count)));
            }
            return result.toString();
        }
        long environmentHash, bytes, calls, routes, mail;
        double tailBytesPerMinute;
        double cost(){return fraction(bytes,q.count);}
        double delivery(){return fraction(q.d5,q.count);}
        double recovery(){return fraction(q.d30,q.count);}
        void checkSameInput(Score baseline){
            require(q.count==baseline.q.count&&q.hash==baseline.q.hash&&environmentHash==baseline.environmentHash,
                "paired runs received different offers or environment");
        }
    }
    static double fraction(long n,long d){return d==0?Double.NaN:(double)n/d;}
    static String value(double v){return Double.isNaN(v)?"":String.format(Locale.ROOT,"%.6f",v);}

    static Score run(String scenario,String policy,int nodes,int measureMs,double send,long seed)throws Exception{
        MeshGrowth.Config c=new MeshGrowth.Config();
        c.steady=true;c.benchmark=true;c.observeContacts=CONTACTS;c.target=nodes;c.measureMs=measureMs;c.observationMs=(int)RECOVERY;
        c.seed=seed;c.send=send;c.relayUnderlay=1;c.steadyUnderlay="closure";c.sparseTrials=true;
        c.persistentContacts=scenario.equals("stable");
        c.profile=c.persistentContacts?"fixed":"drift";
        if(c.persistentContacts){c.toggle=0;c.loss=0;}
        else{c.toggle=.04;c.loss=.10;}
        try(MeshRuntime.World w=new MeshRuntime.World(c.target,c.seed,c.loss,c.latencyMin,c.latencyMax)){
            w.pairedPackets=true;
            configure(w,policy);
            MeshGrowth.Growth g=new MeshGrowth.Growth(c,w);
            g.run();
            Score s=new Score();
            s.environmentHash=g.environmentHash;s.routes=g.peakRoutingRecords;s.mail=g.peakRelayMail;
            require(g.peakOnline==nodes&&w.messages.size()==g.cohortSize&&g.cohortSize==g.attemptsAtGrowth,
                "every workload offer must be reflected in the application");
            MeshGrowth.Oracle oracle=CONTACTS?new MeshGrowth.Oracle(g.contacts,nodes,c.latencyMin):null;
            for(MeshRuntime.Message m:w.messages){
                require(m.sent>=g.measureStartMs&&m.sent<g.measureEndMs,"offer not in measurement window");
                s.q.add(m,w.now);
                if(CONTACTS)s.observe(m,g.contacts,oracle,c.latencyMax);
            }
            require(s.q.count>0,"empty offer cohort; increase --measure-ms or --nodes");
            long[] bytes=new long[nodes];
            for(int u=0;u<nodes;u++){
                bytes[u]=w.nodes[u].udpPayloadBytes-g.benchBytesBefore[u];
                s.bytes+=bytes[u];s.calls+=w.nodes[u].udpCalls-g.benchCallsBefore[u];
            }
            Arrays.sort(bytes);
            s.tailBytesPerMinute=bytes[(int)Math.ceil(nodes*.95)-1]*60000.0/(c.measureMs+c.observationMs);
            return s;
        }
    }

    static void configure(MeshRuntime.World w,String policy){
        w.peerRelays=!policy.equals("standard-main");
        w.useRelayClientDefaults=policy.equals(BASELINE);
        w.packedRelays=policy.startsWith("packed-");
        w.advertisedCopies=policy.equals("packed-1")?1:PeerRelay.COPIES;
    }

    static String row(String scenario,String policy,int nodes,int measure,double send,long seed,Score s,Score baseline){
        Quality q=s.q;
        return String.join(",",scenario,Long.toString(seed),Integer.toString(nodes),Integer.toString(measure),Double.toString(send),policy,
            Long.toHexString(q.hash),Long.toHexString(s.environmentHash),
            value(fraction(q.d1,q.count)),value(s.delivery()),value(s.recovery()),
            value(fraction(q.a5,q.count)),value(fraction(q.a30,q.count)),value(fraction(q.warm5,q.warm)),
            value(fraction(q.cold30,q.cold)),value(s.cost()),value(fraction(s.calls,q.count)),value(s.tailBytesPerMinute),
            Long.toString(s.routes),Long.toString(s.mail),value(s.delivery()-baseline.delivery()),
            value(s.recovery()-baseline.recovery()),value(s.cost()-baseline.cost()))+s.contacts();
    }

    static void selfTest()throws Exception{
        Quality q=new Quality();
        MeshRuntime.Message a=new MeshRuntime.Message(0,1,1,100,true,true);
        a.delivered=5100;a.confirmed=5101;q.add(a,30100);
        MeshRuntime.Message b=new MeshRuntime.Message(0,1,2,100,true,false);
        q.add(b,30100);
        require(q.count==2&&q.d1==0&&q.d5==1&&q.d30==1&&q.a5==0&&q.a30==1
            &&q.warm==1&&q.warm5==1&&q.cold==1&&q.cold30==0,"deadline, ACK, and offline denominator");
        try{q.add(b,30099);throw new IllegalStateException("accepted truncated observation");}
        catch(AssertionError expected){}
        MeshGrowth.Config c=new MeshGrowth.Config();c.steady=true;c.benchmark=true;c.pathHint="current";
        try(MeshRuntime.World w=new MeshRuntime.World(3,1,0,20,20)){
            try{new MeshGrowth.Growth(c,w);throw new IllegalStateException("accepted privileged route");}
            catch(IllegalArgumentException expected){}
        }
        try(MeshRuntime.World w=new MeshRuntime.World(3,1,0,20,20)){
            configure(w,BASELINE);
            // Even non-default simulator settings must leave the app defaults intact.
            w.packedRelays=true;w.advertisedCopies=1;w.directGraceMs=99;
            w.join();
            PeerRelay actual=w.nodes[0].app.node.relay;
            SimApp app=new SimApp(w.root.resolve("reference-app").toFile(),null,new SimApp.Memory());
            try{
                app.node.enableRelay();
                PeerRelay ref=app.node.relay;
                require(actual.advertisedCopies==ref.advertisedCopies&&actual.packed==ref.packed
                    &&actual.paced==ref.paced&&actual.compact==ref.compact&&actual.directGraceMs==ref.directGraceMs,
                    "field baseline must use the same relay defaults as the app");
            }finally{app.close();}
        }
        System.out.println("PASS ratio, deadline, ACK, full observation window, no-hint guard, and field defaults");
    }

    static Set<String> choices(String input,String[] allowed){
        Set<String> out=new LinkedHashSet<>(Arrays.asList(input.split(",",-1)));
        for(String s:out)if(!Arrays.asList(allowed).contains(s))throw new IllegalArgumentException("Unknown choice: "+s);
        return out;
    }
    public static void main(String[] args)throws Exception{
        if(args.length==1&&args[0].equals("--self-test")){selfTest();return;}
        if(args.length==1&&args[0].equals("--help")){
            System.out.println("benchmark [--nodes N] [--seeds 42,43] [--measure-ms N] [--send-p P] "
                +"[--scenarios stable,churn] [--algorithms field-main,standard-main,packed-1,packed-2]");
            return;
        }
        int nodes=32,measure=10000;
        double send=.10;
        Set<Long> seeds=new LinkedHashSet<>(Arrays.asList(42L,43L));
        Set<String> scenarios=new LinkedHashSet<>(Arrays.asList(SCENARIOS));
        Set<String> policies=new LinkedHashSet<>(Arrays.asList(BASELINE));
        for(int i=0;i<args.length;i+=2){
            if(i+1==args.length)throw new IllegalArgumentException("Missing option value: "+args[i]);
            String arg=args[i+1];
            switch(args[i]){
                case "--nodes":nodes=Integer.parseInt(arg);break;
                case "--measure-ms":measure=Integer.parseInt(arg);break;
                case "--send-p":send=MeshRuntime.probability(arg);break;
                case "--seeds":
                    seeds.clear();for(String s:arg.split(",",-1))seeds.add(Long.parseLong(s));break;
                case "--scenarios":scenarios=choices(arg,SCENARIOS);break;
                case "--algorithms":policies=choices(arg,POLICIES);break;
                default:throw new IllegalArgumentException("Unknown benchmark option: "+args[i]);
            }
        }
        if(nodes<3||nodes>10000||measure<500||measure>300000||send<=0)throw new IllegalArgumentException("Invalid benchmark size");
        System.out.println(HEADER+(CONTACTS?
            ",direct_5s,miss_direct_5s,miss_no_direct_5s,mean_first_direct_5s_ms,feasible_5s"
            +",direct_30s,miss_direct_30s,miss_no_direct_30s,mean_first_direct_30s_ms,feasible_30s":""));
        for(String scenario:scenarios)for(long seed:seeds){
            Score baseline=run(scenario,BASELINE,nodes,measure,send,seed);
            // Emit a pair only after both runs have passed their input identity checks.
            for(String policy:policies){
                Score s=policy.equals(BASELINE)?baseline:run(scenario,policy,nodes,measure,send,seed);
                s.checkSameInput(baseline);
                System.out.println(row(scenario,policy,nodes,measure,send,seed,s,baseline));
            }
        }
    }
}
