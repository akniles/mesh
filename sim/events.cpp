#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;
Edge edge(int a, int b) { return std::minmax(a, b); }

struct Options {
    int nodes=1000, ticks=100000, degree=8, ttl=1000;
    uint64_t seed=42;
    double initialOnline=.7, randomContact=.15;
    // Create link, go offline, send, come online, lose link.
    std::array<double,5> p{.36,.10,.27,.12,.10};
    std::string trace;
};

struct Random {
    std::mt19937_64 engine;
    explicit Random(uint64_t seed): engine(seed) {}
    double unit() { return static_cast<double>(engine() >> 11) * 0x1p-53; }
    int pick(int size) {
        const auto bound=static_cast<uint64_t>(size);
        const uint64_t reject=(uint64_t(0)-bound)%bound;
        uint64_t x;
        do { x=engine(); } while(x<reject);
        return static_cast<int>(x%bound);
    }
};

// Dense index sets make sampling and removal constant time.
struct Pool {
    std::vector<int> values, slot;
    explicit Pool(int n): slot(n,-1) {}
    void add(int v) { slot[v]=static_cast<int>(values.size()); values.push_back(v); }
    void remove(int v) {
        int i=slot[v], tail=values.back();
        values[i]=tail; slot[tail]=i; values.pop_back(); slot[v]=-1;
    }
    bool has(int v) const { return slot[v]>=0; }
    int sample(Random& r) const { return values.empty()?-1:values[r.pick(static_cast<int>(values.size()))]; }
    int size() const { return static_cast<int>(values.size()); }
};

struct Interval { int begin, end; Edge link; };
struct Message { int from, to, start, delivered=-1; bool reachable=false; };
struct Tick {
    int kind=5, from=-1, to=-1, online=0, edges=0, components=0, message=-1;
    bool applied=false;
};
enum Event { Add, Offline, Send, Online, Drop, Idle };
constexpr std::array<const char*,6> names{"link_up","offline","send","online","link_down","idle"};

struct Rollback {
    struct Change { int child, parentSize; };
    std::vector<int> parent, size;
    std::vector<Change> history;
    int components;
    explicit Rollback(int n): parent(n), size(n,1), components(n) { std::iota(parent.begin(),parent.end(),0); }
    int root(int v) const { while(parent[v]!=v) v=parent[v]; return v; }
    void join(Edge e) {
        int a=root(e.first), b=root(e.second);
        if(a==b) return;
        if(size[a]<size[b]) std::swap(a,b);
        history.push_back({b,size[a]});
        parent[b]=a; size[a]+=size[b]; --components;
    }
    void undo(size_t count) {
        while(history.size()>count) {
            Change c=history.back(); history.pop_back();
            size[parent[c.child]]=c.parentSize;
            parent[c.child]=c.child; ++components;
        }
    }
};

// Half-open active intervals; leaf t describes the graph after event t.
class Timeline {
    int leaves=1;
    std::vector<std::vector<Edge>> links;
    void walk(int v,int left,int right,Rollback& d,std::vector<Tick>& ticks,std::vector<Message>& messages) const {
        if(left>=static_cast<int>(ticks.size())) return;
        size_t checkpoint=d.history.size();
        for(Edge e:links[v]) d.join(e);
        if(right-left==1) {
            Tick& t=ticks[left];
            t.components=d.components-static_cast<int>(d.parent.size())+t.online;
            if(t.message>=0) {
                Message& m=messages[t.message];
                m.reachable=d.root(m.from)==d.root(m.to);
            }
        } else {
            int mid=(left+right)/2;
            walk(2*v,left,mid,d,ticks,messages);
            walk(2*v+1,mid,right,d,ticks,messages);
        }
        d.undo(checkpoint);
    }
public:
    explicit Timeline(int n) { while(leaves<n) leaves*=2; links.resize(2*leaves); }
    void add(Interval x) {
        for(int l=x.begin+leaves,r=x.end+leaves;l<r;l/=2,r/=2) {
            if(l%2) links[l++].push_back(x.link);
            if(r%2) links[--r].push_back(x.link);
        }
    }
    void count(int nodes,std::vector<Tick>& ticks,std::vector<Message>& messages) const {
        Rollback d(nodes);
        walk(1,0,leaves,d,ticks,messages);
    }
};

class Model {
    struct Link { Edge pair; int since; };
    Options opt;
    Random rng;
    Pool online, offline;
    std::vector<std::set<int>> adjacency;
    std::vector<Link> links;
    std::unordered_map<uint64_t,int> slot;
    std::unordered_map<uint64_t,std::deque<int>> pending;
    std::vector<Interval> intervals;

    static uint64_t key(Edge e) {
        return (static_cast<uint64_t>(e.first)<<32)|static_cast<uint32_t>(e.second);
    }
    int other(int v) { int w=rng.pick(opt.nodes-1); return w+(w>=v); }
    int known(int v) {
        int hop=1+rng.pick(opt.degree/2);
        return (v+(rng.pick(2)?hop:opt.nodes-hop))%opt.nodes;
    }
    void deliver(Edge e,int t) {
        const auto it=pending.find(key(e));
        if(it==pending.end()) return;
        for(int i:it->second) if(t-messages[i].start<=opt.ttl) messages[i].delivered=t;
        pending.erase(it);
    }
    bool add(int a,int b,int t) {
        if(a==b||!online.has(a)||!online.has(b)) return false;
        Edge e=edge(a,b);
        if(!slot.emplace(key(e),static_cast<int>(links.size())).second) return false;
        links.push_back({e,t});
        adjacency[a].insert(b); adjacency[b].insert(a);
        deliver(e,t);
        return true;
    }
    void drop(Edge e,int t) {
        const auto k=key(e);
        const auto i=slot.at(k);
        intervals.push_back({links[i].since,t,e});
        links[i]=links.back(); slot[key(links[i].pair)]=i; links.pop_back(); slot.erase(k);
        adjacency[e.first].erase(e.second); adjacency[e.second].erase(e.first);
    }
    void leave(int v,int t) {
        while(!adjacency[v].empty()) drop(edge(v,*adjacency[v].begin()),t);
        online.remove(v); offline.add(v);
    }
    int send(int a,int b,int t) {
        const auto k=key(edge(a,b));
        int id=static_cast<int>(messages.size());
        messages.push_back({a,b,t});
        if(slot.count(k)) messages.back().delivered=t;
        else pending[k].push_back(id);
        return id;
    }
public:
    std::vector<Tick> ticks;
    std::vector<Message> messages;
    explicit Model(Options o): opt(o),rng(o.seed),online(o.nodes),offline(o.nodes),adjacency(o.nodes) {
        for(int v=0;v<o.nodes;++v) (rng.unit()<o.initialOnline?online:offline).add(v);
        ticks.reserve(o.ticks);
    }
    void step() {
        int at=static_cast<int>(ticks.size());
        Tick t;
        double d=rng.unit();
        for(int k=0;k<5;++k) { if(d<opt.p[k]) { t.kind=k; break; } d-=opt.p[k]; }
        switch(t.kind) {
            case Add:
                t.from=online.sample(rng);
                if(t.from>=0) {
                    t.to=rng.unit()<opt.randomContact?other(t.from):known(t.from);
                    t.applied=add(t.from,t.to,at);
                }
                break;
            case Offline:
                t.from=online.sample(rng);
                if(t.from>=0) { leave(t.from,at);t.applied=true; }
                break;
            case Send:
                t.from=online.sample(rng);
                if(t.from>=0) { t.to=known(t.from);t.message=send(t.from,t.to,at);t.applied=true; }
                break;
            case Online:
                t.from=offline.sample(rng);
                if(t.from>=0) { offline.remove(t.from);online.add(t.from);t.applied=true; }
                break;
            case Drop:
                if(!links.empty()) {
                    auto e=links[rng.pick(static_cast<int>(links.size()))].pair;
                    t.from=e.first;t.to=e.second;drop(e,at);t.applied=true;
                }
                break;
            default: break;
        }
        t.online=online.size(); t.edges=static_cast<int>(links.size()); ticks.push_back(t);
    }
    void count() {
        int end=static_cast<int>(ticks.size());
        Timeline tree(end);
        for(auto x:intervals) tree.add(x);
        for(auto l:links) tree.add({l.since,end,l.pair});
        tree.count(opt.nodes,ticks,messages);
    }
    void verifyAgainstBfs() const;
};

void require(bool ok,const char* why) { if(!ok) throw std::runtime_error(why); }

void Model::verifyAgainstBfs() const {
    for(int t=0;t<static_cast<int>(ticks.size());++t) {
        std::vector<std::vector<int>> g(opt.nodes);
        auto add=[&](Edge e){g[e.first].push_back(e.second);g[e.second].push_back(e.first);};
        for(auto x:intervals) if(x.begin<=t&&t<x.end) add(x.link);
        for(auto l:links) if(l.since<=t) add(l.pair);
        std::vector<int> color(opt.nodes,-1);
        int c=0, edges=0;
        for(int v=0;v<opt.nodes;++v) {
            edges+=static_cast<int>(g[v].size());
            if(color[v]>=0) continue;
            std::vector<int> queue{v};color[v]=c;
            for(size_t i=0;i<queue.size();++i)
                for(int w:g[queue[i]]) if(color[w]<0){color[w]=c;queue.push_back(w);}
            ++c;
        }
        const Tick& at=ticks[t];
        require(edges/2==at.edges,"edge count mismatch");
        require(c-opt.nodes+at.online==at.components,"component count mismatch");
        if(at.message>=0) {
            const auto& m=messages[at.message];
            require(m.reachable==(color[m.from]==color[m.to]),"reachability mismatch");
            int expected=-1;Edge e=edge(m.from,m.to);
            auto first=[&](int begin,int end) {
                int when=std::max(t,begin);
                if(when<end && when-t<=opt.ttl && (expected<0||when<expected)) expected=when;
            };
            for(auto x:intervals) if(x.link==e) first(x.begin,x.end);
            for(auto l:links) if(l.pair==e) first(l.since,static_cast<int>(ticks.size()));
            require(expected==m.delivered,"queued delivery or TTL mismatch");
        }
    }
}

void selfTest() {
    // Triangle: remove a cycle edge, then remove the remaining bridge.
    Timeline tree(4);
    tree.add({0,4,{0,1}});tree.add({0,2,{1,2}});tree.add({0,1,{0,2}});tree.add({3,4,{1,2}});
    std::vector<Tick> t(4);std::vector<Message> m;
    for(int i=0;i<4;++i){t[i].online=3;t[i].message=i;m.push_back({0,2,i});}
    tree.count(4,t,m);
    require(t[0].components==1&&t[1].components==1&&t[2].components==2&&t[3].components==1,"triangle timeline");
    require(m[0].reachable&&m[1].reachable&&!m[2].reachable&&m[3].reachable,"bridge reachability");
    Options o;o.nodes=12;o.degree=4;o.ticks=1200;
    for(uint64_t k=0;k<20;++k) {
        o.seed=k;o.ttl=k%3==0?0:15;
        if(k%2==0) o.initialOnline=0; else o.initialOnline=1;
        Model sim(o);for(int i=0;i<o.ticks;++i) sim.step();
        sim.count();sim.verifyAgainstBfs();
    }
    std::cout<<"PASS triangle/bridge, churn, connectivity vs BFS and queued delivery/TTL vs interval scan\n";
}

long long integer(const std::string& s) {
    size_t i=0;auto v=std::stoll(s,&i);
    if(i!=s.size()) throw std::invalid_argument("invalid integer: "+s);
    return v;
}
double probability(const std::string& s) {
    size_t i=0;double v=std::stod(s,&i);
    if(i!=s.size()||!std::isfinite(v)||v<0||v>1) throw std::invalid_argument("invalid probability: "+s);
    return v;
}
int bounded(const std::string& s,int max) {
    auto v=integer(s);
    if(v<0||v>max) throw std::invalid_argument("integer out of bounds: "+s);
    return static_cast<int>(v);
}

void report(const Options& o,const Model& sim) {
    long long components=0,online=0,edges=0;
    int reachable=0, immediate=0, delivered=0, expired=0, pending=0;
    std::vector<int> delay;
    std::array<int,6> attempted{},applied{};
    for(auto t:sim.ticks) {
        components+=t.components;online+=t.online;edges+=t.edges;
        ++attempted[t.kind];applied[t.kind]+=t.applied;
    }
    for(auto m:sim.messages) {
        reachable+=m.reachable;
        if(m.delivered>=0) {
            ++delivered;immediate+=m.delivered==m.start;delay.push_back(m.delivered-m.start);
        } else if(o.ticks-1-m.start>=o.ttl) ++expired;
        else ++pending;
    }
    std::sort(delay.begin(),delay.end());
    auto quantile=[&](int percent){ return delay.empty()?-1:delay[(percent*delay.size()+99)/100-1]; };
    std::cout<<"nodes,ticks,seed,known_degree,initial_online,random_contact,ttl,p1,p2,p3,p4,p5,mean_online,mean_edges,mean_online_components,sent,direct_now,multihop_now,direct_by_end,expired,pending,p50_ticks,p95_ticks";
    for(auto n:names) std::cout<<','<<n<<"_attempts,"<<n<<"_applied";
    std::cout<<'\n'<<o.nodes<<','<<o.ticks<<','<<o.seed<<','<<o.degree<<','<<o.initialOnline<<','<<o.randomContact<<','<<o.ttl;
    for(double p:o.p) std::cout<<','<<p;
    std::cout<<std::fixed<<std::setprecision(4)<<','<<double(online)/o.ticks<<','<<double(edges)/o.ticks<<','<<double(components)/o.ticks
      <<','<<sim.messages.size()<<','<<immediate<<','<<reachable<<','<<delivered<<','<<expired<<','<<pending<<','<<quantile(50)<<','<<quantile(95);
    for(size_t i=0;i<names.size();++i) std::cout<<','<<attempted[i]<<','<<applied[i];
    std::cout<<'\n';
    if(o.trace.empty()) return;
    std::ofstream out(o.trace);
    if(!out) throw std::runtime_error("cannot open trace: "+o.trace);
    out<<"tick,event,from,to,applied,online,edges,components,multihop_now,direct_delivery_tick\n";
    for(int i=0;i<o.ticks;++i) {
        const auto& t=sim.ticks[i];
        out<<i<<','<<names[t.kind]<<','<<t.from<<','<<t.to<<','<<t.applied<<','<<t.online<<','<<t.edges<<','<<t.components<<',';
        if(t.message>=0) { const auto& m=sim.messages[t.message];out<<m.reachable<<','<<m.delivered; }
        else out<<',';
        out<<'\n';
    }
    out.close();
    if(!out) throw std::runtime_error("failed writing trace: "+o.trace);
}

int main(int argc,char** argv) try {
    Options o;bool degreeSet=false;
    for(int i=1;i<argc;++i) {
        std::string k=argv[i];
        if(k=="--help") {
            std::cout<<"events [--nodes N] [--ticks T] [--seed S] [--known-degree D] [--ttl T]\n"
                       "       [--initial-online P] [--random-contact P] [--p1 P .. --p5 P] [--trace file.csv]\n"
                       "events --self-test\n";
            return 0;
        }
        if(k=="--self-test"&&argc==2) { selfTest();return 0; }
        if(++i==argc) throw std::invalid_argument("missing value for "+k);
        std::string s=argv[i];
        if(k=="--nodes") o.nodes=bounded(s,1000000);
        else if(k=="--ticks") o.ticks=bounded(s,2000000);
        else if(k=="--ttl") o.ttl=bounded(s,2000000);
        else if(k=="--seed") { auto v=integer(s);if(v<0) throw std::invalid_argument("seed must be nonnegative");o.seed=static_cast<uint64_t>(v); }
        else if(k=="--known-degree") { o.degree=bounded(s,999999);degreeSet=true; }
        else if(k=="--initial-online") o.initialOnline=probability(s);
        else if(k=="--random-contact") o.randomContact=probability(s);
        else if(k=="--trace") o.trace=s;
        else if(k.size()==4&&k.substr(0,3)=="--p"&&k[3]>='1'&&k[3]<='5') o.p[k[3]-'1']=probability(s);
        else throw std::invalid_argument("unknown option: "+k);
    }
    if(!degreeSet) o.degree=std::min(o.degree,2*((o.nodes-1)/2));
    require(o.nodes>=3&&o.ticks>=1,"need at least 3 nodes and 1 tick");
    require(o.degree>=2&&o.degree<o.nodes&&o.degree%2==0,"known degree must be even and in [2,nodes)");
    require(std::accumulate(o.p.begin(),o.p.end(),0.0)<=1+1e-12,"probabilities p1..p5 must sum to at most 1");
    Model sim(o);for(int i=0;i<o.ticks;++i) sim.step();
    sim.count();report(o,sim);
    return 0;
} catch(const std::exception& e) { std::cerr<<"events: "<<e.what()<<'\n';return 1; }
