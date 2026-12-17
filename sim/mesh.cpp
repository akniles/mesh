#include <bits/stdc++.h>
using namespace std;
constexpr int DAY=1440, INF=99999;
struct Phone {
    bitset<DAY*2> online;
    int sessions=0, zone=0, start=0;
};
int contact(const Phone& a,const Phone& b,int from,int end){
    if(from>end) return INF;
    auto common=a.online & b.online;
    int t=from ? common._Find_next(from-1) : common._Find_first();
    return t<=end?t:INF;
}
struct Stats {
    vector<int> delays;
    int no_overlap=0,rescued=0,copies=0,empty=0;
    void record(int delay,bool apart,int sent){
        no_overlap+=apart;
        rescued+=apart && delay<INF;
        copies+=sent;
        empty+=sent==0;
        delays.push_back(delay);
    }
    void print(){
        sort(delays.begin(),delays.end());
        int n=delays.size();
        auto by=[&](int t){return upper_bound(delays.begin(),delays.end(),t)-delays.begin();};
        cout<<n<<','<<by(1)<<','<<by(60)<<','<<by(DAY)<<','<<no_overlap<<','<<rescued<<','<<copies<<','<<empty;
        for(int p:{50,95,99}){
            auto k=by(DAY);
            cout<<','<<(k?delays[(k*p-1)/100]:-1);
        }
        cout<<'\n';
    }
};
#ifndef SIM_TEST
int main(int argc,char** argv){
    if(argc!=6) return 1;
    int n=stoi(argv[1]),seed=stoi(argv[2]),duration=stoi(argv[3]),reach=stoi(argv[4]),trials=stoi(argv[5]);
    assert(n>=100 && n%20==0 && duration>0 && duration<=30 && reach>=0 && reach<=100);
    mt19937 rng(seed);
    vector<Phone> phones(n);
    for(int i=0;i<n;i++){
        Phone& p=phones[i];
        p.zone=(i/20)%6*180;
        p.sessions=array<int,4>{4,8,16,32}[rng()%4];
        for(int d=0;d<2;d++) for(int j=0;j<p.sessions;j++){
            int t=(p.zone+int(rng()%960))%DAY+d*DAY;
            if(d==0 && j==0) p.start=t;
            for(int k=t;k<min(t+duration,2*DAY);k++) p.online.set(k);
        }
    }
    map<string,Stats> results;
    for(int trial=0;trial<trials;trial++){
        int a=rng()%n;
        int b=(a/20)*20+(a%20+1+rng()%19)%20;
        int t=phones[a].start, end=t+DAY;
        int overlap=contact(phones[a],phones[b],t,end);
        int direct=int(rng()%100)<reach?overlap:INF;
        results["direct"].record(direct==INF?INF:direct-t,overlap==INF,0);
        struct Candidate {int deposit, tie, delivery, rate;};
        vector<Candidate> pool;
        unordered_set<int> known{a,b};
        for(int count=1;count<=32;count++){
            int c;
            do { c=rng()%n; } while(!known.insert(c).second);
            int deposit=contact(phones[a],phones[c],t,end);
            int delivery=contact(phones[c],phones[b],deposit,end);
            if(int(rng()%100)>=reach) deposit=INF;
            if(int(rng()%100)>=reach) delivery=INF;
            pool.push_back({deposit,count,delivery,phones[c].sessions});
            if(count!=8 && count!=32) continue;
            for(bool ranked:{false,true}){
                auto candidates=pool;
                if(ranked){
                    stable_sort(candidates.begin(),candidates.end(),[](auto x,auto y){return x.rate>y.rate;});
                    candidates.resize(8);
                }
                stable_sort(candidates.begin(),candidates.end(),[](auto x,auto y){return x.deposit<y.deposit;});
                int sent=0,arrival=direct;
                // No global ACK: continue depositing until direct contact or budget exhausted.
                for(auto c:candidates){
                    if(c.deposit>=direct || sent==3) break;
                    sent++;
                    arrival=min(arrival,c.delivery);
                }
                string key=ranked?"top8of":"random";
                if(!ranked || count==32) results[key+to_string(count)].record(arrival==INF?INF:arrival-t,overlap==INF,sent);
            }
        }
    }
    for(auto& [label,r]:results){
        cout<<n<<','<<seed<<','<<duration<<','<<reach<<','<<label<<',';
        r.print();
    }
}
#endif
