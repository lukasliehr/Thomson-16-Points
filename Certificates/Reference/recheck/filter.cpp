// Independent input path. Read plantri planar_code and use only necessary
// degree and integer count conditions. Output 16 rows per graph as uint16.
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <string>
#ifdef NDEBUG
#error assertions required
#endif
int main() {
    for (char c:std::string(">>planar_code<<")) assert(getchar()==c);
    long long all=0, degrees=0, admissible=0, count[2][7]={};
    constexpr int max_four[2][7]={{9,8,7,7,6,5,4},{-1,6,6,5,4,-1,-1}};
    while(true){
        int n=getchar();
        if(n==EOF)break;
        assert(n==16);++all;
        uint16_t a[16]={};
        int m=0,n4=0;
        bool good=true;
        for(int i=0;i<16;++i){
            for(int j;(j=getchar())!=0;){
                assert(1<=j && j<=16 && j!=i+1);
                unsigned v=1u<<(j-1);
                assert(!(a[i]&v));
                a[i]|=v;
            }
            int d=std::popcount(a[i]);
            m+=d;
            assert(d>=4);
            n4+=d==4;
            if(d>6) good=false;
        }
        assert(m%2==0 && 72<=m && m<=84);m/=2;
        if(!good)continue;
        ++degrees;
        int t=0;
        for(int i=0;i<16;++i)for(int j=0;j<i;++j){
            assert(((a[i]>>j)&1)==((a[j]>>i)&1));
            if((a[i]>>j)&1)t+=std::popcount(unsigned(a[i]&a[j])&((1u<<j)-1));
        }
        int h=t-2*m+56;
        assert(h>=0);
        if(h>1||n4>max_four[h][m-36])continue;
        ++count[h][m-36];++admissible;
        assert(fwrite(a,2,16,stdout)==16);
    }
    assert(feof(stdin)&&!ferror(stdin)&&fflush(stdout)==0);
    fprintf(stderr,"generated %lld, max degree <=6 %lld, count conditions %lld\n",all,degrees,admissible);
    for(int h=0;h<2;++h)for(int i=0;i<7;++i)fprintf(stderr,"H=%d m=%d %lld\n",h,i+36,count[h][i]);
}
