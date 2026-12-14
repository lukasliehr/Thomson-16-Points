#pragma once
#include <array>
#include <cassert>
#include <cstdint>

// Route the card labels i to host labels perm[i]. The seven controls
// are consumed in low-byte-first order at distances 1,2,4,8,4,2,1.
// Each control has one bit per lower switch position in increasing order.
namespace Tail {
using Perm = std::array<uint8_t,16>;

inline int lowerIndex(int i, int d) { return ((i & ~(2*d-1))>>1) | (i & (d-1)); }

inline uint64_t switches(const Perm &perm) {
    Perm p=perm;
    uint64_t mask=0;
    for(int h=0;h<3;h++) {
        const int d=1<<h;
        Perm inv{},middle{};
        int seen=0;
        for(int i=0;i<16;++i){
            assert(p[i]<16 && !(seen&(1<<p[i])));
            seen|=1<<p[i]; inv[p[i]]=i;
        }
        // Every input pair and every output pair use opposite middle rails.
        int rail[16];
        for(auto& x:rail)x=-1;
        for(int i=0;i<16;i++)if(rail[i]<0){
            int j=i;
            do {
                rail[j]=0; rail[j^d]=d;
                j=inv[p[j^d]^d];
            } while(j!=i);
        }
        for(int i=0;i<16;i++){
            int u=(i&~d)|rail[i],v=(p[i]&~d)|rail[i];
            middle[u]=v;
            if(!(i&d)&&i!=u)mask|=uint64_t(1)<<(8*(6-h)+lowerIndex(i,d));
            if(!(p[i]&d)&&p[i]!=v)mask|=uint64_t(1)<<(8*h+lowerIndex(p[i],d));
        }
        p=middle;
    }
    for(int i=0;i<8;i++){
        assert((p[i]&7)==i && (p[i^8]^8)==p[i]);
        if(p[i]!=i)mask|=uint64_t(1)<<(24+i);
    }
    return mask;
}

inline Perm completePerm(const Perm &prefix,int n) {
    Perm result=prefix;
    unsigned used=0;
    for(int i=0;i<n;++i){
        assert(prefix[i]<16&&!(used&(1u<<prefix[i])));
        used|=1u<<prefix[i];
    }
    for(int i=0;i<16;++i)if(!(used>>i&1u))result[n++]=i;
    assert(n==16);return result;
}
inline Perm routed(uint64_t mask){
    Perm p{};
    for(int i=0;i<16;++i){
        int w=i;
        for(int h=6;h>=0;--h){
            int d=1<<(h<=3?h:6-h);
            if(mask>>(8*h+lowerIndex(w,d))&1)w^=d;
        }
        p[i]=w;
    }
    return p;
}
} // namespace Tail
