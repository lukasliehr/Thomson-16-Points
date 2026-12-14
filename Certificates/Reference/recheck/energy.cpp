// Second checker, direct 128-bit integer operations on every leaf.
// Compiled with signed-overflow checking. No project includes.
#include <cstdint>
#include <cstdio>
#include <bit>
#include <cassert>
#include <algorithm>
#ifdef NDEBUG
#error assertions required
#endif
using Z=__int128;
using namespace std;
constexpr Z unit=Z(1)<<30,tableUnit=Z(1)<<36;
constexpr int leaf_count=263418;
int64_t table[11][32][13][6][2];
struct Record { unsigned char type[120],left[120],right[120]; int16_t v[21][16]; };
static_assert(sizeof(Record)==1032 && endian::native==endian::little);
Z verify(const Record& x){
    Z bound=0;
    for(auto& row:x.v)for(int z:row)bound-=Z(z)*z*tableUnit;
    int pos=0;
    for(int i=0;i<16;++i)for(int j=i+1;j<16;++j){
        auto t=x.type[pos],a=x.left[pos],b=x.right[pos];++pos;
        assert(t<11&&a<b&&b<=32);
        Z weights[6]={unit,0,0,0,0,0};
        for(int r=0;r<21;++r){
            int d=(r<9?1:r<12?2:r<16?3:r<19?4:5);
            weights[d]+=Z(x.v[r][i])*x.v[r][j];
        }
        Z low=Z(1)<<115;
        for(int k=a;k<b;++k)for(auto& co:table[t][k]){
            Z value=0;
            for(int d=0;d<6;++d)value+=weights[d]*co[d][weights[d]<0];
            low=min(low,value);
        }
        bound+=low;
    }
    assert(bound*1000000000>Z(92911655303LL)*unit*tableUnit);
    return bound;
}
int main(){
    assert(fread(table,sizeof(table),1,stdin)==1);
    Z least=Z(1)<<115;
    Record x;
    int worst=0;
    for(int j=1;j<=leaf_count;j++){
        assert(fread(&x,sizeof(x),1,stdin)==1);
        Z v=verify(x);
        if(v<least)least=v,worst=j;
    }
    assert(getchar()==EOF&&!ferror(stdin));
    printf("PASS  %d rational inequalities, smallest floor in units of 1e-12 %lld at record %d\n",
           leaf_count,(long long)(least*1000000000000LL/(unit*tableUnit)),worst);
}
