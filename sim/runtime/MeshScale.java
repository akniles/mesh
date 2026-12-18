package mesh.direct;

import java.util.Random;

/** Network scheduler capacity only. No chat instances, packets, crypto or routing. */
final class MeshScale {
    static final class Bench {
        final int n;
        final boolean[] online, up;
        final int[] a,b,offset,incident;
        final Random presence,edges,offers;
        long presenceVisits,edgeVisits,offerVisits,flips,transitions,offered,available,incidentVisits;
        int onlineNow,upNow;
        Bench(int n,long seed){
            this.n=n;online=new boolean[n];up=new boolean[2*n];
            a=new int[up.length];b=new int[up.length];offset=new int[n+1];incident=new int[2*up.length];
            presence=new Random(seed^0x632be59bd9b4e019L);
            edges=new Random(seed^0x94d049bb133111ebL);
            offers=new Random(seed^0x8538bc3cd12905afL);
            Random topology=new Random(seed);
            // Two outbound candidate contacts per node, represented as undirected contacts.
            // Reciprocal selections can produce parallel candidates in this load fixture.
            for(int u=0;u<n;u++){
                online[u]=true;
                int v=topology.nextInt(n-1);if(v>=u)v++;
                int w=topology.nextInt(n-2),lo=Math.min(u,v),hi=Math.max(u,v);
                if(w>=lo)w++;if(w>=hi)w++;
                a[2*u]=a[2*u+1]=u;b[2*u]=v;b[2*u+1]=w;
                offset[u+1]+=2;offset[v+1]++;offset[w+1]++;
            }
            for(int u=0;u<n;u++)offset[u+1]+=offset[u];
            int[] next=offset.clone();
            for(int e=0;e<up.length;e++){
                incident[next[a[e]]++]=e;incident[next[b[e]]++]=e;
            }
            onlineNow=n;
        }
        void flip(int u){
            flips++;
            boolean state=online[u]=!online[u];
            onlineNow+=state?1:-1;
            if(!state)for(int j=offset[u];j<offset[u+1];j++){
                incidentVisits++;
                int e=incident[j];if(up[e]){up[e]=false;upNow--;transitions++;}
            }
        }
        void edge(int e,double draw,double increase,double decrease){
            if(!online[a[e]]||!online[b[e]])return;
            if(up[e]){
                if(draw<decrease){up[e]=false;upNow--;transitions++;}
            }else if(draw<increase){up[e]=true;upNow++;transitions++;}
        }
        void offer(int u){
            offered++;
            int e=2*u+offers.nextInt(2);
            if(up[e])available++;  // Offers with a live physical direct edge, not deliveries.
        }
        void tick(boolean sparse,double p,double u,double d,double q){
            if(sparse){
                MeshTrials.Cursor c=new MeshTrials.Cursor(presence,n,p);
                for(int i;(i=c.next())>=0;){presenceVisits++;flip(i);}
                double bound=Math.max(u,d);
                c=new MeshTrials.Cursor(edges,up.length,bound);
                for(int i;(i=c.next())>=0;){edgeVisits++;edge(i,edges.nextDouble()*bound,u,d);}
                c=new MeshTrials.Cursor(offers,n,q);
                for(int i;(i=c.next())>=0;){offerVisits++;offer(i);}
            }else{
                for(int i=0;i<n;i++){presenceVisits++;if(presence.nextDouble()<p)flip(i);}
                for(int i=0;i<up.length;i++){edgeVisits++;edge(i,edges.nextDouble(),u,d);}
                for(int i=0;i<n;i++){offerVisits++;if(offers.nextDouble()<q)offer(i);}
            }
        }
        void verify(){
            int verifiedOnline=0,verifiedUp=0;
            for(boolean state:online)if(state)verifiedOnline++;
            for(int e=0;e<up.length;e++)if(up[e]){
                if(!online[a[e]]||!online[b[e]])throw new AssertionError("offline link");
                verifiedUp++;
            }
            if(verifiedOnline!=onlineNow||verifiedUp!=upNow||available>offered)throw new AssertionError("accounting");
        }
    }

    static void selfTest(){
        Random rng=new Random(42);
        if(new MeshTrials.Cursor(rng,5,0).next()!=-1)throw new AssertionError("zero probability");
        MeshTrials.Cursor all=new MeshTrials.Cursor(rng,5,1);
        for(int i=0;i<5;i++)if(all.next()!=i)throw new AssertionError("probability one");
        if(all.next()!=-1||all.next()!=-1)throw new AssertionError("past limit");
        if(new MeshTrials.Cursor(rng,0,.4).next()!=-1)throw new AssertionError("empty range");
        int[] counts=new int[23];
        int adjacent=0;
        for(int trial=0;trial<20000;trial++){
            MeshTrials.Cursor c=new MeshTrials.Cursor(rng,counts.length,.13);
            int last=-2;
            for(int i;(i=c.next())>=0;){
                if(i<=last||i>=counts.length)throw new AssertionError("order and bounds");
                if(i==last+1)adjacent++;
                counts[i]++;last=i;
            }
        }
        for(int c:counts)if(Math.abs(c-2600)>250)throw new AssertionError("Bernoulli marginal");
        if(Math.abs(adjacent-7436)>500)throw new AssertionError("adjacent joint frequency");
        Bench dense=new Bench(13,42),sparse=new Bench(13,42);
        for(int i=0;i<8;i++){
            dense.tick(false,i%2,1,1,1);sparse.tick(true,i%2,1,1,1);
            dense.verify();sparse.verify();
            if(dense.flips!=sparse.flips||dense.transitions!=sparse.transitions||
               dense.upNow!=sparse.upNow||dense.offered!=sparse.offered||dense.available!=sparse.available)
                throw new AssertionError("extreme cases must agree");
        }
        System.out.println("PASS geometric schedule bounds, marginal/joint frequencies and topology accounting");
    }
    public static void main(String[] args){
        if(args.length==1&&args[0].equals("--self-test")){selfTest();return;}
        if(args.length!=4)throw new IllegalArgumentException("N TICKS ordinary|rare dense|sparse");
        int n=Integer.parseInt(args[0]),ticks=Integer.parseInt(args[1]);
        if(n<3||n>5_000_000||ticks<1||ticks>1_000_000)throw new IllegalArgumentException("size or horizon");
        boolean sparse=args[3].equals("sparse"),rare=args[2].equals("rare");
        if(!sparse&&!args[3].equals("dense")||!rare&&!args[2].equals("ordinary"))throw new IllegalArgumentException("mode or profile");
        long start=System.nanoTime();
        Bench bench=new Bench(n,42);
        long prepared=System.nanoTime();
        for(int t=0;t<ticks;t++)bench.tick(sparse,rare?.0004:.04,rare?.0035:.35,rare?.0015:.15,rare?.001:.10);
        long end=System.nanoTime();
        bench.verify();
        System.out.println("nodes,candidates,ticks,profile,scheduler,setup_ms,tick_ms,presence_visits,edge_visits,offer_visits,incident_visits,flips,transitions,offered,offers_with_live_edge");
        System.out.println(n+","+bench.up.length+","+ticks+","+args[2]+","+args[3]+","+(prepared-start)/1_000_000+","+(end-prepared)/1_000_000+","+
            bench.presenceVisits+","+bench.edgeVisits+","+bench.offerVisits+","+bench.incidentVisits+","+bench.flips+","+bench.transitions+","+bench.offered+","+bench.available);
    }
}
