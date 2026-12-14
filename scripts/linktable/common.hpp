#pragma once
#include <bit>
#include <cstdint>

// Witnesses for N16.Graph.Fan.invalidNow and N16.Graph.Fan.invalid.
// Exactly zero means no witness was found. The row g.a[i] has bit j
// set precisely for an edge from i to j. A new point has index g.n.
namespace linktable {
using U = std::uint32_t;

inline U low(int n) { return (U(1) << n)-1; }
inline U token(int i,int j,int a,int b,int c) {
    return U(i) | U(j)<<4 | U(a)<<8 | U(b)<<12 | U(c)<<16 | 15u<<20;
}

template<class Graph>
inline U pair(const Graph& g,U set,int i,int j,int c) {
    while(set) {
        const int a=std::countr_zero(set);
        set&=set-1;
        const U rest=set & ~U(g.a[a]);
        if(rest)return token(i,j,a,std::countr_zero(rest),c);
    }
    return 0;
}

template<class Graph>
inline U triple(const Graph& g,U set,int i,int j) {
    if(std::popcount(set)<3)return 0;
    while(set) {
        const int c=std::bit_width(set)-1;
        set&=low(c);
        if(const U hit=pair(g,set & ~U(g.a[c]),i,j,c))return hit;
    }
    return 0;
}

template<class Graph>
inline U invalidNow(const Graph& g) {
    for(int j=1;j<g.n;j++) {
        const U y=g.a[j];
        for(U rest=low(j)&~y;rest;rest&=rest-1) {
            const int i=std::countr_zero(rest);
            if(const U hit=triple(g,y&U(g.a[i]),i,j))return hit;
        }
    }
    return 0;
}

template<class Graph>
inline U invalid(const Graph& g,U m) {
    for(U rest=low(g.n)&~m;rest;rest&=rest-1) {
        const int i=std::countr_zero(rest);
        if(const U hit=triple(g,m&U(g.a[i]),i,g.n))return hit;
    }
    for(U jt=m;jt;jt&=jt-1) {
        const int j=std::countr_zero(jt);
        const U y=g.a[j];
        for(U it=m&low(j)&~y;it;it&=it-1) {
            const int i=std::countr_zero(it);
            if(const U hit=pair(g,y&U(g.a[i])&~m,i,j,g.n))return hit;
        }
    }
    return 0;
}
} // namespace linktable

namespace linktable {
// The fourth nibble after the anchor pair is either the fourth distinct
// common neighbor, or 15 for a triple not inducing exactly two edges.
template<class Graph>
inline U combo(const Graph& g,U set,int i,int j,U m) {
    if(std::popcount(set)<3)return 0;
    int a=std::countr_zero(set);set&=set-1;
    int b=std::countr_zero(set);set&=set-1;
    int c=std::countr_zero(set);set&=set-1;
    if(set)return (token(i,j,a,b,c)&0xfffff)|(U(std::countr_zero(set))<<20);
    const U cc=c==g.n?m:U(g.a[c]);
    int n=((g.a[b]>>a)&1)+((cc>>a)&1)+((cc>>b)&1);
    return n==2 ? 0 : token(i,j,a,b,c);
}

template<class Graph>
inline U strongInvalidNow(const Graph& g) {
    for(int j=1;j<g.n;j++) {
        const U y=g.a[j];
        for(U rest=low(j)&~y;rest;rest&=rest-1) {
            const int i=std::countr_zero(rest);
            if(const U hit=combo(g,y&U(g.a[i]),i,j,0))return hit;
        }
    }
    return 0;
}

template<class Graph>
inline U strongInvalid(const Graph& g,U m) {
    for(U rest=low(g.n)&~m;rest;rest&=rest-1) {
        const int i=std::countr_zero(rest);
        if(const U hit=combo(g,m&U(g.a[i]),i,g.n,m))return hit;
    }
    for(U jt=m;jt;jt&=jt-1) {
        const int j=std::countr_zero(jt);
        const U y=g.a[j];
        for(U it=m&low(j)&~y;it;it&=it-1) {
            const int i=std::countr_zero(it);
            if(const U hit=combo(g,(y&U(g.a[i]))|(1u<<g.n),i,j,m))return hit;
        }
    }
    return 0;
}
} // namespace linktable
