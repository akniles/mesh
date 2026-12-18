package mesh.direct;

import java.util.Random;

/** Fixed-duration offers. A node's clock is independent of population and protocol. */
final class MeshLoad {
    final int slots;
    final double rate;
    final long seed;
    MeshLoad(int slots,double rate,long seed){
        this.slots=slots;this.rate=rate;this.seed=seed;
    }
    MeshTrials.Cursor offers(int node){
        return new MeshTrials.Cursor(new Random(mix(seed^node)),slots,rate);
    }
    int contact(int node,int slot,int degree){
        return (int)Math.floorMod(mix((seed^0x632be59bd9b4e019L)^((long)node<<32)^slot),(long)degree);
    }
    private static long mix(long x){
        x=(x^(x>>>30))*0xbf58476d1ce4e5b9L;
        x=(x^(x>>>27))*0x94d049bb133111ebL;
        return x^(x>>>31);
    }
    // Same production workload generator, without running a million virtual phones.
    public static void main(String[] args){
        if(args.length!=4)throw new IllegalArgumentException("N SLOTS OFFER_PROBABILITY SEED");
        int n=Integer.parseInt(args[0]),slots=Integer.parseInt(args[1]);
        double p=Double.parseDouble(args[2]);
        long seed=Long.parseLong(args[3]);
        if(n<100||slots<1||!Double.isFinite(p)||p<0||p>1)throw new IllegalArgumentException("Invalid load audit");
        MeshLoad load=new MeshLoad(slots,p,seed);
        long total=0,first100Fingerprint=0;
        int max=0;
        for(int i=0;i<n;i++){
            int count=0;
            MeshTrials.Cursor offers=load.offers(i);
            for(int slot;(slot=offers.next())>=0;){
                ++count;
                if(i<100)first100Fingerprint=mix(first100Fingerprint^((long)i<<32)^slot);
            }
            total+=count;max=Math.max(max,count);
        }
        System.out.println("nodes,slots,p,seed,offers,max_offers_per_node,first100_schedule_fingerprint");
        System.out.println(n+","+slots+","+p+","+seed+","+total+","+max+","+Long.toUnsignedString(first100Fingerprint,16));
    }
}
