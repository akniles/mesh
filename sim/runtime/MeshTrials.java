package mesh.direct;

import java.util.Random;

/** Bernoulli trial stream in ascending index order, without visiting failures. */
final class MeshTrials {
    static final class Cursor {
        private final Random rng;
        private final int limit;
        private final double logFailure;
        private int index=-1;
        Cursor(Random rng,int limit,double probability){
            this.rng=rng;this.limit=limit;
            logFailure=probability==0?0:Math.log1p(-probability);
            if(probability==0)index=limit;
        }
        int next(){
            if(index>=limit)return -1;
            // Distance to the next success is geometric. Handle p=1 without RNG.
            if(logFailure==Double.NEGATIVE_INFINITY)return ++index<limit?index:-1;
            double gap=Math.floor(Math.log1p(-rng.nextDouble())/logFailure)+1;
            if(gap>=limit-(double)index){index=limit;return -1;}
            return index+=(int)gap;
        }
    }

    private MeshTrials(){}
}
