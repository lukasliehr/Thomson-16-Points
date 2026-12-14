// Integer dyadic subdivision. Input is a pair of full degree-24 Bernstein tensors,
// rounded below for slack and above for determinant. Compile as C++20 (signed >>).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <vector>
using I = int64_t;
using Wide = __int128;
constexpr int n=25, N=n*n*n;
using Tensor=std::array<I,N>;
struct Box {Tensor p,d;};
I loss=0, nodes=0;
constexpr int maxdepth=45;
std::vector<std::unique_ptr<Box>> work;

bool positive(const Box &b) {
    // Look for a nonnegative rational u/v such that p+loss >= (u/v) d.
    I u=0,v=1;
    for(int i=0;i<N;i++){
        I a=b.p[i]+loss;
        if(a>=0)continue;
        I d=b.d[i];
        if(d>=0)return false;
        if(Wide(a)*v<Wide(d)*u){u=-a;v=-d;}
    }
    if(!u)return true;
    for(int i=0;i<N;i++)
        if(b.d[i]>0 && Wide(b.p[i]+loss)*v < Wide(u)*b.d[i])return false;
    return true;
}
template<int up> void split(const Tensor &x, Tensor &l, Tensor &r, int s) {
    for(int base=0;base<N;base+=n*s){
        for(int i=0;i<s;i++){
            int b=base+i;
            I t[n];
            for(int j=0;j<n;j++)t[j]=x[b+j*s];
            l[b]=t[0];r[b+(n-1)*s]=t[n-1];
            for(int k=1;k<n;k++){
                for(int j=0;j<n-k;j++)t[j]=(t[j]+t[j+1]+up)>>1;
                l[b+k*s]=t[0];r[b+(n-1-k)*s]=t[n-1-k];
            }
        }
    }
}
void check(const Box &b,int depth) {
    ++nodes;
    if(positive(b))return;
    if(depth==maxdepth) {
        // Find a smaller safe correction than the worst (possibly infeasible)
        // corner. The upper endpoint always has a proof.
        I lo=loss,hi=std::max(loss,-*std::min_element(b.p.begin(),b.p.end()));
        while(hi-lo>16384) {
            loss=lo+(hi-lo)/2;
            if(positive(b))hi=loss;
            else lo=loss;
        }
        loss=hi;
        return;
    }
    Box &left=*work[2*depth],&right=*work[2*depth+1];
    // Choose a coordinate. This choice has no bearing on the proof.
    int axis=depth%3;
    int stride=axis==0?n*n:axis==1?n:1;
    split<0>(b.p,left.p,right.p,stride);
    split<1>(b.d,left.d,right.d,stride);
    check(left,depth+1);check(right,depth+1);
}
int main(int argc,char **argv){
    if(argc!=2 || std::atoi(argv[1])!=n-1)return 2;
    std::ios::sync_with_stdio(false);
    Box original;
    for(Tensor* t:{&original.p,&original.d}) for(I &v:*t)
        if(!(std::cin>>v)||v<-(I(1)<<61)||v>(I(1)<<61))return 3;
    for(int i=0;i<2*maxdepth;i++)work.emplace_back(new Box);
    check(original,0);
    std::cout<<loss<<" "<<nodes<<"\n";
}
