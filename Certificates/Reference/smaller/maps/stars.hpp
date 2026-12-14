#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif

// Graph has fields n, c (closed), a[16], and a constructor from a pattern key.
// Only a positive embedding, verified by check(), can cause a rejection.
template<class Graph> struct StarIndex {
    using M=unsigned;
    using U=uint64_t;
    static constexpr M b(int j) {return 1u<<j;}
    static constexpr M lo(int n) {return b(n)-1;}
    static constexpr int pc(M x) {return __builtin_popcount(x);}
    static constexpr int ct(M x) {return __builtin_ctz(x);}
    static M extract(M x,M mask) {
#if defined(__BMI2__)
        return _pext_u32(x,mask);
#else
        M m=0,t=1;
        for(;mask;mask&=mask-1,t<<=1)if(x&b(ct(mask)))m|=t;
        return m;
#endif
    }
    static int signature(const Graph& g, M neighbors) {
        int row=0,shift=0;
        for(M tail=neighbors;tail;tail&=tail-1) {
            int v=ct(tail);
            M after=tail&(tail-1);
            row|=extract(g.a[v],after)<<shift;
            shift+=pc(after);
        }
        return row;
    }
    struct Link {
        int type=0;
        // For each canonical position give its index in the sorted neighbors.
        std::vector<std::array<uint8_t,6>> orders;
    };
    std::vector<Link> links[7];
    U submask[64]={},subsets[34][64]={};
    void load_links(const std::string& path) {
        for(int d=0;d<=6;d++)links[d].resize(b(d*(d-1)/2));
        std::ifstream in(path);
        if(!in)std::abort();
        std::string line;
        int type=0;
        while(getline(in,line)) {
            Graph g(line.substr(0,line.find(' ')));
            int d=g.n-1;
            if(d<4 || d>6) continue;
            if(g.c!=b(d) || ++type>33)std::abort();
            int p[6]={0,1,2,3,4,5};
            do {
                std::array<uint8_t,6> inv={};
                int code=0,r=0;
                for(int i=0;i<d;i++) {
                    inv[p[i]]=i;
                    for(int j=i+1;j<d;j++,r++) if(g.a[p[i]]&b(p[j]))code|=b(r);
                }
                auto &e=links[d][code];
                e.type=type;
                e.orders.push_back(inv);
            }while(std::next_permutation(p,p+d));
        }
        if(type!=33)std::abort();
        for(M m=0;m<64;m++)for(M t=m;t;t&=t-1)submask[m]|=63ull<<(6*ct(t));
    }

    struct Child {M on,off; int child;};
    struct Node {std::vector<Child> children; int hit=0;};
    struct Hit {int id;std::array<uint8_t,16> order;};
    struct Witness {Graph g;std::string key;uint64_t used=0;};
    std::vector<Node> trie{1};
    std::vector<Witness> patterns{1};
    std::vector<Hit> hits{1};
    std::unordered_map<U,int> roots;
    int primary=0,rest=0;
    int edge(int v,M on,M off) {
        for(auto c:trie[v].children)if(c.on==on && c.off==off)return c.child;
        int w=trie.size();
        trie[v].children.push_back({on,off,w});
        trie.emplace_back();
        return w;
    }
    void end(int v,int id,const std::array<uint8_t,16> &order) {
        if(trie[v].hit)return;
        trie[v].hit=hits.size();
        hits.push_back({id,order});
    }
    void ordinary(int id) {
        const auto &p=patterns[id].g;
        int v=0;
        M used=0;
        std::array<uint8_t,16> order={};
        for(int t=0;t<p.n;t++) {
            int best=-1,x=-1;
            for(M m=lo(p.n)^used;m;m&=m-1) {
                int i=ct(m);
                int score=100*pc(used&p.a[i])+150*int(bool(p.c&b(i)))+pc(p.a[i]);
                if(score>best)best=score,x=i;
            }
            M k=0;
            for(int j=0;j<t;j++)if(p.a[x]&b(order[j]))k|=b(j);
            M closure=(p.c&b(x))?(pc(p.a[x])+1)<<16:0;
            v=edge(v,k|closure,lo(t)^k);
            used|=b(x);order[t]=x;
        }
        end(v,id,order);
        rest++;
    }
    // A witness with a closed center adjacent to all other closed labels.
    // Once its star is in place, all remaining vertices are open. Organize
    // them by the mask on the star's ordered neighbors, then the masks on
    // already added vertices outside the star.
    void put(int id) {
        const auto &p=patterns[id].g;
        int types[16]={};
        int root=-1,best=0;
        for(M m=p.c;m;m&=m-1) {
            int i=ct(m),d=pc(p.a[i]);
            if(d>6)return ordinary(id);
            auto &link=links[d][signature(p,p.a[i])];
            if(!(types[i]=link.type))return ordinary(id);
            if((p.c&~(p.a[i]|b(i)))==0) {
                int val=100*d-int(link.orders.size());
                if(val>best)root=i,best=val;
            }
        }
        if(root<0)return ordinary(id);
        const int d=pc(p.a[root]);
        const Link& link=links[d][signature(p,p.a[root])];
        int neighbors[6],nn=0;
        for(M m=p.a[root];m;m&=m-1)neighbors[nn++]=ct(m);
        for(auto &perm:link.orders) {
            std::array<uint8_t,16> order={};
            order[0]=root;
            U key=U(link.type)<<36;
            M need=0;
            for(int j=0;j<d;j++) {
                int v=neighbors[perm[j]];
                order[1+j]=v;
                if(p.c&b(v))need|=b(j),key|=U(types[v])<<(6*j);
            }
            for(int j=0;j<64;j++)if((j&need)==need)subsets[link.type][j]|=1ull<<need;
            auto [it,created]=roots.try_emplace(key,trie.size());
            if(created)trie.emplace_back();
            int v=it->second;
            M used=b(root)|p.a[root];
            for(int t=0;t<p.n-d-1;t++) {
                int high=-1,x=-1;
                for(M m=lo(p.n)^used;m;m&=m-1) {
                    int i=ct(m);
                    int value=100*pc(p.a[i]&used)+pc(p.a[i]);
                    if(value>high)high=value,x=i;
                }
                M a=0,extra=0;
                for(int j=0;j<d;j++)if(p.a[x]&b(order[1+j]))a|=b(j);
                for(int j=0;j<t;j++)if(p.a[x]&b(order[d+1+j]))extra|=b(j);
                v=edge(v,a|(extra<<6),lo(t)^extra);
                order[d+1+t]=x;
                used|=b(x);
            }
            end(v,id,order);
        }
        primary++;
    }
    void load(const std::string &path) {
        std::ifstream in(path);
        if(!in)std::abort();
        std::string line;
        while(getline(in,line)) {
            if(line.empty())continue;
            std::string key=line.substr(0,line.find(' '));
            patterns.push_back({Graph(key),key,0});
            put(patterns.size()-1);
        }
    }
    // Explicit injection, induced adjacencies, and requested closures.
    int check(const Graph &g,int hit,const int *image) {
        const Hit &h=hits[hit];
        auto &w=patterns[h.id];
        const Graph &p=w.g;
        M seen=0,used=0;
        int f[16]={};
        for(int i=0;i<p.n;i++) {
            int x=h.order[i],y=image[i];
            if(x<0 || x>=p.n || y<0 || y>=g.n || (seen&b(x)) || (used&b(y)))std::abort();
            seen|=b(x);used|=b(y);f[x]=y;
        }
        for(int i=0;i<p.n;i++) {
            M expected=0;
            for(M m=p.a[i];m;m&=m-1)expected|=b(f[ct(m)]);
            if((g.a[f[i]]&used)!=expected)std::abort();
            if((p.c&b(i)) && (!(g.c&b(f[i])) || g.a[f[i]]!=expected))std::abort();
        }
        w.used++;
        return h.id;
    }
    struct Query {
        StarIndex &db;
        const Graph &g;
        int image[16];
        M bydeg[17],group[64];
        int ordinary(int v,int t,M left) {
            const auto &node=db.trie[v];
            if(node.hit)return db.check(g,node.hit,image);
            for(auto c:node.children) {
                M a=left&bydeg[c.on>>16];
                for(M t=c.on&65535;t && a;t&=t-1)a&=g.a[image[ct(t)]];
                for(M t=c.off;t && a;t&=t-1)a&=~g.a[image[ct(t)]];
                for(M m=a;m;m&=m-1) {
                    int x=ct(m);
                    image[t]=x;
                    if(int id=ordinary(c.child,t+1,left^b(x)))return id;
                }
            }
            return 0;
        }
        int star(int v,int offset,int t,M left) {
            const auto &node=db.trie[v];
            if(node.hit)return db.check(g,node.hit,image);
            for(auto c:node.children) {
                M a=left&group[c.on&63];
                for(M m=c.on>>6;m && a;m&=m-1)a&=g.a[image[offset+ct(m)]];
                for(M m=c.off;m && a;m&=m-1)a&=~g.a[image[offset+ct(m)]];
                for(M m=a;m;m&=m-1) {
                    int x=ct(m);
                    image[offset+t]=x;
                    if(int id=star(c.child,offset,t+1,left^b(x)))return id;
                }
            }
            return 0;
        }
        int run(bool fallback) {
            const Link *link[16];
            for(M m=g.c;m;m&=m-1) {
                int i=ct(m),d=pc(g.a[i]);
                if(d>6)std::abort();
                link[i]=&db.links[d][signature(g,g.a[i])];
            }
            for(M m=g.c;m;m&=m-1) {
                int r=ct(m),d=pc(g.a[r]);
                int type=link[r]->type;
                if(!type)continue;
                int neighbors[6],nn=0;
                for(M t=g.a[r];t;t&=t-1)neighbors[nn++]=ct(t);
                const auto &perm=link[r]->orders[0];
                image[0]=r;
                U types=0;
                M available=0;
                for(int j=0;j<d;j++) {
                    int v=neighbors[perm[j]];
                    image[1+j]=v;
                    if(g.c&b(v))available|=b(j),types|=U(link[v]->type)<<(6*j);
                }
                M left=lo(g.n)^(g.a[r]|b(r));
                bool built=false;
                for(U q=db.subsets[type][available];q;q&=q-1) {
                    int req=__builtin_ctzll(q);
                    U key=(U(type)<<36) | (types&db.submask[req]);
                    auto it=db.roots.find(key);
                    if(it==db.roots.end())continue;
                    if(!built) {
                        built=true;
                        std::fill(group,group+64,0);
                        for(M k=left;k;k&=k-1) {
                            int i=ct(k);
                            M code=0;
                            for(int j=0;j<d;j++)code|=((g.a[i]>>image[1+j])&1u)<<j;
                            group[code]|=b(i);
                        }
                    }
                    if(int id=star(it->second,d+1,0,left))return id;
                }
            }
            if(!fallback)return 0;
            std::fill(bydeg,bydeg+17,0);
            bydeg[0]=lo(g.n);
            for(M m=g.c;m;m&=m-1)bydeg[1+pc(g.a[ct(m)])]|=b(ct(m));
            return ordinary(0,0,lo(g.n));
        }
    };
    int test(const Graph& g,bool fallback=true) {
        Query q{*this,g,{},{},{}};
        return q.run(fallback);
    }
};
