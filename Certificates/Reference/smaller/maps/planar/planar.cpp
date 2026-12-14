// Stationary K4-free search. See README.md for coverage.
// Build with g++ -O3 -march=native -std=c++20 planar.cpp -o planar
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
#ifdef NDEBUG
#error Assertions must be enabled for the replay
#endif
using namespace std;
using Mask = unsigned;
using Count = unsigned long long;
inline Mask bit(int i) { return 1u << i; }
inline Mask low(int n) { return bit(n)-1; }
inline int cnt(Mask m) { return popcount(m); }
inline int first(Mask m) { return countr_zero(m); }
#define EACH(i,m) for (Mask rem_##i=(m), i;rem_##i && ((i=first(rem_##i)),true);rem_##i &= rem_##i-1)

struct Graph {
    int n = 0;
    Mask c = 0, a[16] = {};
    int deg(int i) const { return cnt(a[i]); }
    Mask all() const { return low(n); }
    void add(Mask s) {
        EACH(i,s) a[i] |= bit(n);
        a[n++] = s;
    }
    void pop() {
        --n;
        EACH(i,a[n]) a[i] ^= bit(n);
        a[n] = 0;
    }
    Graph() = default;
    explicit Graph(const string &key) {
        n=stoi(key);
        size_t pos=key.find('.')+1, end=key.find('.',pos)+1;
        assert(1<=n && n<=16 && end==pos+n+1);
        for(int i=0;i<n;++i) {
            assert(key[pos+i]=='0' || key[pos+i]=='1');
            if(key[pos+i]=='1') c|=bit(i);
        }
        int j=0;
        for(size_t h=key.size();h>end;) {
            char x=key[--h];
            int b=x>='a'?x-'a'+10:x-'0';
            assert(0<=b && b<16);
            for(int t=0;t<4;t++,j++) if(b&bit(t)) {
                assert(j<n*n);
                a[n-1-j/n] |= bit(j%n);
            }
        }
        for(int i=0;i<n;i++) {
            assert(!(a[i]&bit(i)));
            EACH(k,a[i]) assert(a[k]&bit(i));
        }
    }
};

inline Mask pack(Mask x,Mask m) {
#if defined(__BMI2__)
    return _pext_u32(x,m);
#else
    Mask out=0,w=1;
    EACH(i,m) {if(x&bit(i))out|=w;w<<=1;}
    return out;
#endif
}
// For an ordered link of size d, store its lower triangle in d*(d-1)/2 bits,
// followed by d bits for already closed neighbours.
struct Link {
    uint8_t ds=0, type=0;
    uint16_t maxrank[3]={};
};
vector<Link> linktab[7];
int ranks[34];

bool has_tri(const Graph &g,Mask s) {
    EACH(i,s) {
        Mask pair=g.a[i]&s&low(i);
        EACH(j,pair)if(g.a[j]&pair)return true;
    }
    return false;
}
bool has_four(const Graph &g){
    for(int i=0;i<g.n;i++)if(has_tri(g,g.a[i]&low(i)))return true;
    return false;
}
void load_links(const string &path) {
    for(int d=0;d<=6;d++)linktab[d].resize(bit(d*(d+1)/2));
    ifstream in(path);
    string line;
    int kept=0;
    while(getline(in,line)) {
        Graph g(line.substr(0,line.find(' ')));
        const int D=g.n-1;
        if(D<4 || D>6 || has_four(g)) continue;
        ++kept;
        assert(cnt(g.c)==1 && g.a[first(g.c)]==(g.all()^g.c));
        int value=100*D;
        EACH(i,g.a[first(g.c)]) {int d=g.deg(i)-1;value+=d*d-10*d;}
        ranks[kept]=50*D+value/2;
        int p[6],l=0;
        EACH(i,g.all()^g.c) p[l++]=i;
        do {
            Mask rows=0,past=0;
            for(int d=0;d<=D;d++) {
                Mask rest=(g.all()^g.c)^past, may=0;
                for(int j=0;j<d;j++) if(!(g.a[p[j]]&rest)) may|=bit(j);
                for(Mask z=may;;z=(z-1)&may) {
                    auto &link=linktab[d][rows|(z<<(d*(d-1)/2))];
                    link.ds|=bit(D);
                    link.maxrank[D-4]=max(int(link.maxrank[D-4]),ranks[kept]);
                    if(d==D)link.type=kept;
                    if(!z) break;
                }
                if(d==D)break;
                for(int j=0;j<d;j++) if(g.a[p[d]]&bit(p[j])) rows|=bit(d*(d-1)/2+j);
                past|=bit(p[d]);
            }
        }while(next_permutation(p,p+D));
    }
    assert(kept==16);
}
inline Link possibilities(const Graph &g,int x) {
    Mask b=g.a[x];
    int d=cnt(b);
    if(d>6)return {};
    int shift=0,r=0;
    Mask rows=0;
    EACH(i,b) {
        rows |= pack(g.a[i]&low(i),b)<<shift;
        shift+=r++;
    }
    Mask high=(g.c & bit(x))?bit(d):low(min(7,d+17-g.n));
    Link link=linktab[d][rows|(pack(g.c,b)<<shift)];
    link.ds&=high;
    return link;
}

struct Walk {
    int k;
    uint8_t v[32];
    int at(int i) const { return v[i>=k?i-k:i]; }
    Mask vertices() const {
        Mask m=0;
        for(int j=0;j<k;j++)m|=bit(v[j]);
        return m;
    }
};
struct Holes {
    int h=0;
    const Walk *f[16];
};
struct Stats {
    Count calls[17]={}, passes[17]={}, masks[17]={}, embedded=0, full=0, unique=0;
    void print() const {
        cerr<<"embeddings "<<embedded<<" full "<<full<<" distinct "<<unique<<"\n";
        for(int n=5;n<=16;n++) cerr<<"n="<<n<<" calls "<<calls[n]<<" passes "<<passes[n]<<" masks "<<masks[n]<<"\n";
    }
} stats;

#include "../stars.hpp"
StarIndex<Graph> db;
using Key=array<uint16_t,16>;
struct Hash {
    size_t operator()(const Key &k) const {
        size_t x=0;
        for(auto r:k)x=x*15485863+r;
        return x;
    }
};
unordered_set<Key,Hash> seen;
void canon(const Graph &g,Mask *color,Key &best) {
    Mask c[16];
    copy(color,color+16,c);
    int order[16];
    iota(order,order+16,0);
    int groups=0;
    while(true) {
        uint64_t sig[16]={};
        for(int i=0;i<16;i++) {
            // All vertices of one color have the same degree. Sort their
            // sorted lists of neighbor colors lexicographically.
            sig[i]=(uint64_t(c[i]+1)<<48)-1;
            EACH(j,g.a[i]) sig[i]-=1ull<<(3*(15-c[j]));
        }
        sort(order,order+16,[&](int i,int j){return sig[i]<sig[j];});
        int t=0;
        for(int j=0;j<16;j++) {
            if(!j || sig[order[j]]!=sig[order[j-1]])++t;
            c[order[j]]=t-1;
        }
        if(t==16) {
            Key a;
            for(int j=0;j<16;j++) {
                Mask m=0;
                EACH(i,g.a[order[j]])m|=bit(c[i]);
                a[j]=m;
            }
            if(a<best)best=a;
            return;
        }
        if(groups==t)break;
        groups=t;
    }
    int start=-1,len=17;
    for(int j=0;j<16;) {
        int l=j+1;
        while(l<16 && c[order[j]]==c[order[l]])++l;
        if(l-j>1 && l-j<len)start=j,len=l-j;
        j=l;
    }
    assert(start>=0);
    for(int k=start;k<start+len;k++) {
        Mask next[16];
        int x=order[k];
        for(int i=0;i<16;i++) next[i]=c[i]+(c[i]>=c[x] && i!=x);
        canon(g,next,best);
    }
}

bool connected4(const Graph &g) {
    for(int i=0;i<16;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++) {
        Mask left=g.all()^(bit(i)|bit(j)|bit(k));
        Mask fringe=left&-left;
        while(fringe) {
            left^=fringe;
            Mask more=0;
            EACH(v,fringe)more|=g.a[v];
            fringe=more&left;
        }
        if(left)return false;
    }
    return true;
}
void finish(const Graph &g) {
    stats.full++;
    Key key;
    key.fill(65535);
    Mask init[16]={};
    for(int i=0;i<16;i++)init[i]=g.deg(i);
    canon(g,init,key);
    if(!seen.insert(key).second)return;
    if(db.test(g,true) || !connected4(g))return;
    ++stats.unique;
    cout<<"16.0000000000000000."<<setfill('0')<<hex;
    cout<<key[0];
    for(int i=1;i<16;i++)cout<<setw(4)<<key[i];
    cout<<dec<<"\n";
}

// Every component in a hole meets at least four distinct open boundary labels.
// Empty holes are induced quadrilaterals, with at most one pentagon.
bool reduce(Graph &g,const Holes &holes,Mask &need,Mask possible[16], Mask roots, uint8_t *type) {
    int s=16-g.n;
    if(!s)g.c=g.all();
    int rootval=999;
    EACH(i,roots)rootval=min(rootval,ranks[possibilities(g,i).type]);
    while(true) {
        Mask old=g.c, must=0;
        int lower[16],upper[16];
        int twice=0,extra=0,fours=0;
        for(int i=0;i<g.n;i++) {
            auto link=possibilities(g,i);
            type[i]=link.type;
            Mask ds=link.ds;
            for(int d=4;d<=6;d++)if(link.maxrank[d-4]<rootval)ds&=~bit(d);
            if(!ds)return false;
            int d=g.deg(i),lo=first(ds),hi=31-countl_zero(ds);
            lower[i]=lo;upper[i]=hi;
            fours+=hi==4;
            if(lo>d)must|=bit(i);
            if(hi==d)g.c|=bit(i);
            twice+=d;
            extra+=hi-d;
        }
        {
            Mask good=roots;
            EACH(i,roots) {
                if(ranks[type[i]]!=rootval) {good^=bit(i);continue;}
                EACH(j,g.c&~bit(i))if(ranks[type[j]]==rootval) {
                    int diff=0;
                    EACH(u,g.a[i]&~g.a[j])diff+=upper[u];
                    EACH(v,g.a[j]&~g.a[i])diff-=lower[v];
                    if(diff<0) {good^=bit(i);break;}
                }
            }
            if(!good)return false;
        }
        int upper_edges=(twice+min(extra+6*s,2*extra+s*(s-1)))/2;
        if(twice>84 || upper_edges<36 || fours>9)return false;
        if(s && cnt(g.all()^g.c)<4)return false;
        Mask can=0;
        int required=0,pentagons=0;
        bool can_use_pentagon=upper_edges>=37 && fours<=8;
        for(int z=0;z<holes.h;z++) {
            const Walk &F=*holes.f[z];
            Mask vs=F.vertices(),sites=vs&~g.c;
            bool cycle=cnt(vs)==F.k && F.k<=5;
            for(int j=0;j<F.k;j++) {
                int i=F.v[j],p=F.at(j+F.k-1),q=F.at(j+1);
                if((bit(i)&g.c) && (p==q || (g.a[p]&bit(q))))return false;
                if(g.a[i]&vs&~(bit(p)|bit(q)))cycle=false;
            }
            if(cnt(sites)<4)sites=0;
            if(!cycle) {
                if(!sites || ++required>s)return false;
            }else if(F.k==5){
                ++pentagons;
                if(!sites) {
                    if(!can_use_pentagon)return false;
                    can_use_pentagon=false;
                }
            }
            possible[z]=sites;
            can|=sites;
        }
        if(required+pentagons>s+int(upper_edges>=37 && fours<=8))return false;
        if(must&~can)return false;
        g.c=g.all()^can;
        if(old==g.c) {need=must;return true;}
    }
}

struct Search {
    Graph g,target;
    int start=11;
    void recurse(const Holes &holes,int w=-1,int base=0,Mask prev=0) {
        int n=g.n;
        if(n<start) {
            Mask s=target.a[n]&g.all();
            for(int z=0;z<holes.h;z++)insert(holes,z,-1,0,0,s);
            return;
        }
        Mask save=g.c;
        if(n==start && !g.c) {g.c=target.c;stats.embedded++;}
        stats.calls[n]++;
        Mask need,possible[16];
        uint8_t type[16];
        if(reduce(g,holes,need,possible,target.c,type) && !db.test(g,false)) {
            stats.passes[n]++;
            if(n==16)finish(g);
            else {
                if(w<0 || (g.c&bit(w))) {
                    int best=-10000000;
                    EACH(i,g.all()^g.c) {
                        int cost=0;
                        for(int z=0;z<holes.h;z++) if(possible[z]&bit(i))cost+=bit(cnt(possible[z]));
                        int v=10000*int(bool(need&bit(i))) - cost + 10*g.deg(i)+cnt(g.c&g.a[i]);
                        if(v>best)best=v,w=i;
                    }
                    assert(w>=0);
                    base=n;prev=bit(n);
                }
                if(!(need&bit(w))) {
                    g.c|=bit(w);
                    recurse(holes);
                    g.c^=bit(w);
                }
                for(int z=0;z<holes.h;z++)if(possible[z]&bit(w))insert(holes,z,w,base,prev,0);
            }
        }
        g.c=save;
    }
    struct Extend {
        Search &search;
        Graph &g;
        const Holes &holes;
        const Walk &F;
        int z,w,base;
        Mask prev,want;
        int pos[6];
        Mask conflict[32];
        void subsets(Mask avail,Mask visible,int r) {
            if(r>0 && ((w<0 && visible==want) ||
               (w>=0 && (visible&bit(w)) && r+15-g.n>=4 && (visible&low(base))<=prev)))
                tryset(visible,r);
            if(r==6)return;
            EACH(j,avail) {
                pos[r]=j;
                subsets(rem_j&~(bit(j)|conflict[j]),visible|bit(F.v[j]),r+1);
            }
        }
        void tryset(Mask visible,int r) {
            int k=F.k;
            // The chosen old ends can only have edges on single boundary steps.
            // A K4 could then arise only by using all three initial corners.
            if(k==3 && r==3)return;
            Walk created[6];
            Holes next=holes;
            next.f[z]=next.f[--next.h];
            for(int j=0;j<r;j++) {
                int e=(j+1==r)?pos[0]+k:pos[j+1];
                if(e==pos[j]+1)continue;
                Walk &f=created[j];
                f.k=e-pos[j]+2;
                assert(f.k<=30 && next.h<16);
                f.v[0]=g.n;
                for(int h=pos[j];h<=e;h++)f.v[h-pos[j]+1]=F.at(h);
                next.f[next.h++]=&f;
            }
            ++stats.masks[g.n];
            g.add(visible);
            search.recurse(next,w,base,visible&low(base));
            g.pop();
        }
        void run() {
            Mask avail=0;
            for(int j=0;j<F.k;j++) {
                int u=F.v[j];
                if((bit(u)&g.c) || (w<0 && !(bit(u)&want)))continue;
                avail|=bit(j);
                conflict[j]=0;
                for(int l=j+1;l<F.k;l++) {
                    int v=F.v[l];
                    if(v==u || ((g.a[u]&bit(v)) && l>j+1 && l+1!=j+F.k))conflict[j]|=bit(l);
                }
            }
            subsets(avail,0,0);
        }
    };
    void insert(const Holes &holes,int z,int w,int base,Mask prev,Mask want) {
        Extend x{*this,g,holes,*holes.f[z],z,w,base,prev,want,{},{}};
        x.run();
    }
    void solve(Graph p) {
        if(has_four(p))return;
        start=p.n;
        int order[16]={};
        int best=-1;
        // Every input contains a triangle. Begin with that triangle, leaving
        // its long side available. Prefer vertices with many known contacts.
        EACH(i,p.all()) EACH(j,p.a[i]&low(i)) EACH(k,p.a[i]&p.a[j]&low(j)) {
            int val=20*cnt(p.c&(bit(i)|bit(j)|bit(k)))+p.deg(i)+p.deg(j)+p.deg(k);
            if(val>best)order[0]=i,order[1]=j,order[2]=k,best=val;
        }
        assert(best>=0 && p.c);
        Mask used=0;
        target=Graph();
        for(int t=0;t<start;t++) {
            if(t>=3) {
                int value=0;
                EACH(i,p.all()^used) {
                    int v=100*cnt(p.a[i]&used)+p.deg(i)+10*int(bool(p.c&bit(i)));
                    if(v>value)value=v,order[t]=i;
                }
                assert(value>=100);
            }
            int u=order[t];
            Mask s=0;
            for(int l=0;l<t;l++)if(p.a[u]&bit(order[l]))s|=bit(l);
            target.add(s);
            if(p.c&bit(u))target.c|=bit(t);
            used|=bit(u);
        }
        g=Graph();
        g.add(0);g.add(1);g.add(3);
        Walk firstface{3,{0,1,2}};
        Holes holes{1,{&firstface}};
        recurse(holes);
    }
};
vector<string> root_keys(const string& links,const string& source) {
    bool direct=source=="direct";
    ifstream in(direct?links:source);
    assert(in.good());
    vector<string> keys;
    string line;
    while(getline(in,line)) {
        auto key=line.substr(0,line.find(' '));
        Graph g(key);
        if(direct) {
            if(g.n<5 || g.n>6 || has_four(g))continue;
            assert(cnt(g.c)==1 && g.a[first(g.c)]==(g.all()^g.c));
        }else assert(g.n==11);
        keys.push_back(key);
    }
    assert(in.eof() && keys.size()==(direct?10:5733));
    if(direct)swap(keys[1],keys[2]);  // redistribute work on three shards
    return keys;
}
int main(int argc,char **argv) {
    // planar links.txt (direct|roots-11.txt) forbid shard-index shard-count used.txt
    assert(argc==7);
    int start=stoi(argv[4]),step=stoi(argv[5]);
    assert(0<=start && start<step);
    load_links(argv[1]);
    db.load_links(argv[1]);
    db.load(argv[3]);
    auto inputs=root_keys(argv[1],argv[2]);
    auto begin=chrono::steady_clock::now();
    int line=0,done=0;
    for(const auto &key:inputs) {
        if((line++)%step!=start)continue;
        Search search;
        search.solve(Graph(key));
        ++done;
        if(done<11 || done%50==0)cerr<<"input "<<line<<" done "<<done<<" full "<<stats.full<<" distinct "<<stats.unique<<" calls "<<accumulate(stats.calls,stats.calls+17,0ull)<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<"\n";
    }
    assert(size_t(line)==inputs.size());
    cerr<<"Shard "<<start<<" of "<<step<<" processed "<<done<<" patterns in "
        <<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<" seconds\n";
    stats.print();
    ofstream out(argv[6]);
    for(auto &p:db.patterns)if(p.used)out<<p.key<<" "<<p.used<<"\n";
    out.close();
    cout.flush();
    if(!out || !cout)abort();
    return 0;
}
