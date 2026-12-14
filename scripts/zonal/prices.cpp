// Fast proposer for the integer pair bounds. There is no trust in this program,
// its input, or its arithmetic. The exported values go through decide +kernel.
#include <cstdint>
#include <cstring>
#include <cassert>
#include <algorithm>
using Z = __int128;
struct Row { Z base; int64_t terms[5]; };
static Row table[11][384];
extern "C" void init(const unsigned char *p){
    for(auto& col:table)for(auto& r:col){
        std::memcpy(&r.base,p,16);p+=16;
        std::memcpy(r.terms,p,40);p+=40;
    }
}
extern "C" int prices(const unsigned char *raw,const unsigned char *tags,
                       const unsigned char *bounds,unsigned char *out){
    int16_t v[21][16];std::memcpy(v,raw,672);
    Z budget=0;
    for(auto& vec:v)for(int w:vec)budget-=Z(w)*w*(Z(1)<<36);
    int p=0;
    for(int i=0;i<16;++i)for(int j=i+1;j<16;++j,++p){
        int l=bounds[2*p],u=bounds[2*p+1],tag=tags[p];
        if(!(l<u&&u<=32&&tag<11))return 1;
        int64_t g[5]={};
        for(int k=0;k<21;++k){
            int d=k<9?0:k<12?1:k<16?2:k<19?3:4;
            g[d]+=int64_t(v[k][i])*v[k][j];
        }
        Z correction=0;
        for(auto& z:g){
            z+=(int64_t(1)<<34);
            if(z<0||z>=(int64_t(1)<<35))return 2;
            correction+=Z(z)<<38;
        }
        Z m=Z(1)<<115;
        for(int k=l*12;k<u*12;++k){
            const auto& row=table[tag][k];
            Z s=row.base;
            for(int d=0;d<5;++d)s+=Z(row.terms[d])*g[d];
            m=std::min(m,s);
        }
        m-=correction;
        if(m<0||m>=(Z(1)<<77))return 3;
        budget+=m-(Z(1)<<76);
        std::memcpy(out+16*(j*(j-1)/2+i),&m,16);
    }
    return budget*1000000000>(Z(92911655303LL)<<66)?0:4;
}
