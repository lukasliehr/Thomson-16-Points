// Untrusted discovery for N16.Separation.Net. All choices replay in Lean.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <vector>
#include <cmath>

using I = int64_t;
using Wide = __int128;
using U = uint32_t;
#ifndef DEGREE
#define DEGREE 12
#endif
constexpr int n=DEGREE+1,N=n*n*n;
using Tensor=std::array<I,N>;
struct Box {Tensor p,g;};
const I max_ratio = (1<<18);
const int limit=48;
std::vector<U> tree;
Box work[2*limit+2];
long leaves=0;
long nodes=0;
long max_depth=0;

bool accept(const Box &b) {
    I u=0,v=1;
    for(int i=0;i<N;i++) {
        I a=b.p[i];
        if(a>=0)continue;
        I g=b.g[i];
        if(g<=0)return false;
        if(Wide(-a)*v>Wide(g)*u){u=-a;v=g;}
    }
    if(!u) { tree.push_back(1);tree.push_back(0);return true; }
    I den=(Wide(max_ratio)*v)/(Wide(v)+u);
    if(!den)return false;
    I num=(Wide(u)*den+v-1)/v;
    while(den+num>max_ratio){den--;num=(Wide(u)*den+v-1)/v;}
    if(!den)return false;
    for(int i=0;i<N;i++)
        if(b.g[i]<0 && Wide(b.p[i])*den < Wide(num)*(-b.g[i]))return false;
    tree.push_back(den);tree.push_back(num);return true;
}

void split(const Tensor &x, Tensor &l, Tensor &r, int s) {
    for(int base=0;base<N;base+=n*s){
        for(int i=0;i<s;i++){
            int b=base+i;
            I t[n];
            for(int j=0;j<n;j++)t[j]=x[b+j*s];
            l[b]=t[0];r[b+(n-1)*s]=t[n-1];
            for(int k=1;k<n;k++){
                for(int j=0;j<n-k;j++)t[j]=(t[j]+t[j+1])>>1;
                l[b+k*s]=t[0];r[b+(n-1-k)*s]=t[n-1-k];
            }
        }
    }
}

bool search(const Box &b,int depth) {
    nodes++;
    if(accept(b)){leaves++;max_depth=std::max<long>(max_depth,depth);return true;}
    if(depth==limit)return false;
    Box &left=work[2*depth],&right=work[2*depth+1];
    int axis=depth%3;
    int stride=axis==0?1:axis==1?n:n*n;
    tree.push_back(0);tree.push_back(axis);
    split(b.p,left.p,right.p,stride);
    split(b.g,left.g,right.g,stride);
    return search(left,depth+1)&&search(right,depth+1);
}

int main() {
    Box in;
    while (fread(&in,sizeof(in),1,stdin)==1) {
        tree.clear();leaves=nodes=max_depth=0;
        bool pass=search(in,0);
        if(!pass)tree.clear();
        U len=tree.size();
        fwrite(&len,sizeof(U),1,stdout);
        if(len)fwrite(tree.data(),sizeof(U),len,stdout);
        fflush(stdout);
    }
}
