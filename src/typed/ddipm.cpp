// Double-double primal-dual interior-point method for
//   max c.x  s.t.  vals_g x[cols_g] + const_g >= 0 (groups),  smat(x[off..]) PSD (blocks),
//                  optionally E x = f (dense, full row rank; range-space elimination; x0 may violate them)
// Dense Schur complement, HKM direction, Mehrotra predictor-corrector, strictly feasible x0.
// Numerical tool only ([N]); no rigor claimed.  Build:
//   g++ -O2 -march=native -fopenmp -ffp-contract=off -o ddipm ddipm.cpp
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <omp.h>
using namespace std;

struct dd { double hi, lo; dd():hi(0),lo(0){} dd(double h):hi(h),lo(0){} dd(double h,double l):hi(h),lo(l){} };
static inline dd qts(double a,double b){ double s=a+b; return dd(s,b-(s-a)); }
static inline dd ts(double a,double b){ double s=a+b; double bb=s-a; return dd(s,(a-(s-bb))+(b-bb)); }
static inline dd tp(double a,double b){ double p=a*b; return dd(p,fma(a,b,-p)); }
static inline dd operator+(const dd&a,const dd&b){ dd s=ts(a.hi,b.hi); s.lo+=a.lo+b.lo; return qts(s.hi,s.lo); }
static inline dd operator-(const dd&a){ return dd(-a.hi,-a.lo); }
static inline dd operator-(const dd&a,const dd&b){ return a+(-b); }
static inline dd operator*(const dd&a,const dd&b){ dd p=tp(a.hi,b.hi); p.lo+=a.hi*b.lo+a.lo*b.hi; return qts(p.hi,p.lo); }
static inline dd operator*(const dd&a,double b){ dd p=tp(a.hi,b); p.lo+=a.lo*b; return qts(p.hi,p.lo); }
static inline dd operator/(const dd&a,const dd&b){
  double q1=a.hi/b.hi; dd r=a-b*q1; double q2=r.hi/b.hi; r=r-b*q2; double q3=r.hi/b.hi;
  dd q=qts(q1,q2); return q+dd(q3); }
static inline dd sqrt(const dd&a){ if(a.hi<=0) return dd(0); double x=1.0/std::sqrt(a.hi); double ax=a.hi*x;
  dd d=a-tp(ax,ax); return qts(ax,d.hi*x*0.5); }
static inline bool operator<(const dd&a,const dd&b){ return a.hi<b.hi||(a.hi==b.hi&&a.lo<b.lo); }
static inline double todbl(const dd&a){ return a.hi+a.lo; }
static inline dd& operator+=(dd&a,const dd&b){ a=a+b; return a; }
static inline dd& operator-=(dd&a,const dd&b){ a=a-b; return a; }

typedef vector<dd> vdd;
struct Group { int64_t m,nc; vector<int64_t> cols; vector<double> vals, cst; };
struct Block { int64_t off,size; };
static int64_t n; static vector<Group> G; static vector<Block> B; static vector<double> cvec;

// ---- small dense helpers (row-major n x n) ----
static bool chol(vdd&A,int64_t m){ // in place lower; returns false if not PD
  for(int64_t j=0;j<m;j++){ dd s=A[j*m+j]; for(int64_t k=0;k<j;k++) s-=A[j*m+k]*A[j*m+k];
    if(!(s.hi>0)) return false; dd l=sqrt(s); A[j*m+j]=l;
    for(int64_t i=j+1;i<m;i++){ dd t=A[i*m+j]; for(int64_t k=0;k<j;k++) t-=A[i*m+k]*A[j*m+k]; A[i*m+j]=t/l; }
    for(int64_t i=0;i<j;i++) A[i*m+j]=dd(0); }
  return true; }
static void cholinv(const vdd&L,int64_t m,vdd&Inv){ // Inv = (L L^T)^-1
  Inv.assign(m*m,dd(0)); vdd y(m);
  for(int64_t c=0;c<m;c++){ for(int64_t i=0;i<m;i++){ dd t=(i==c)?dd(1.0):dd(0.0); for(int64_t k=0;k<i;k++) t-=L[i*m+k]*y[k]; y[i]=t/L[i*m+i]; }
    for(int64_t i=m-1;i>=0;i--){ dd t=y[i]; for(int64_t k=i+1;k<m;k++) t-=L[k*m+i]*Inv[k*m+c]; Inv[i*m+c]=t/L[i*m+i]; } } }
static void matmul(const vdd&A,const vdd&Bm,int64_t m,vdd&C){ C.assign(m*m,dd(0));
  for(int64_t i=0;i<m;i++) for(int64_t k=0;k<m;k++){ dd a=A[i*m+k]; if(a.hi==0&&a.lo==0) continue; for(int64_t j=0;j<m;j++) C[i*m+j]+=a*Bm[k*m+j]; } }
static const double SQ2=1.4142135623730951, SQ2lo=-9.667293313452913e-17;
static inline dd sq2(){ return dd(SQ2,SQ2lo); }
static void smat(const dd*v,int64_t m,vdd&F){ F.assign(m*m,dd(0)); int64_t p=0; dd is2=dd(1.0)/sq2();
  for(int64_t j=0;j<m;j++) for(int64_t i=0;i<=j;i++,p++){ if(i==j) F[i*m+i]=v[p]; else { dd t=v[p]*is2; F[i*m+j]=t; F[j*m+i]=t; } } }
static void svec(const vdd&F,int64_t m,dd*v){ int64_t p=0; for(int64_t j=0;j<m;j++) for(int64_t i=0;i<=j;i++,p++) v[p]=(i==j)?F[i*m+i]:F[i*m+j]*sq2(); }
static bool pd_after(const vdd&F,const vdd&dF,int64_t m,dd a){ vdd T(m*m); for(int64_t i=0;i<m*m;i++) T[i]=F[i]+dF[i]*a; return chol(T,m); }
static double maxstep_psd(const vdd&F,const vdd&dF,int64_t m){ // largest a in (0,1] (approx) keeping F+a dF PD
  if(pd_after(F,dF,m,dd(1.0))) return 1.0; double lo=0,hi=1; for(int it=0;it<30;it++){ double mid=0.5*(lo+hi); if(pd_after(F,dF,m,dd(mid))) lo=mid; else hi=mid; if(hi-lo<1e-3*hi) break; } return lo; }

int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage: ddipm in.bin out.bin [mu0 maxit tol step mustop]\n"); return 2; }
  double mu0=argc>3?atof(argv[3]):1e3; int maxit=argc>4?atoi(argv[4]):200; double tol=argc>5?atof(argv[5]):1e-14;
  double stepf=argc>6?atof(argv[6]):0.95; double mustop=argc>7?atof(argv[7]):1e-24; double regrel=argc>8?atof(argv[8]):1e-28;
  FILE*f=fopen(argv[1],"rb"); if(!f){ perror("open"); return 2; }
  int64_t ng,nb; if(fread(&n,8,1,f)!=1||fread(&ng,8,1,f)!=1||fread(&nb,8,1,f)!=1) return 2;
  cvec.resize(n); vector<double> x0(n); if(fread(cvec.data(),8,n,f)!=(size_t)n||fread(x0.data(),8,n,f)!=(size_t)n) return 2;
  G.resize(ng); int64_t mtot=0;
  for(auto&g:G){ if(fread(&g.m,8,1,f)!=1||fread(&g.nc,8,1,f)!=1) return 2; g.cols.resize(g.nc); g.vals.resize(g.m*g.nc); g.cst.resize(g.m);
    if(fread(g.cols.data(),8,g.nc,f)!=(size_t)g.nc||fread(g.vals.data(),8,g.m*g.nc,f)!=(size_t)(g.m*g.nc)||fread(g.cst.data(),8,g.m,f)!=(size_t)g.m) return 2; mtot+=g.m; }
  B.resize(nb); int64_t nupsd=0; for(auto&b:B){ if(fread(&b.off,8,1,f)!=1||fread(&b.size,8,1,f)!=1) return 2; nupsd+=b.size; }
  int64_t neq=0; vector<double> Em, fe;
  if(fread(&neq,8,1,f)==1&&neq>0){ Em.resize((size_t)neq*n); fe.resize(neq);
    if(fread(Em.data(),8,(size_t)neq*n,f)!=(size_t)(neq*n)||fread(fe.data(),8,neq,f)!=(size_t)neq) return 2; } else neq=0;
  fclose(f);
  vdd yq(neq), dyq(neq), re(neq); vector<vdd> Wq(neq); vdd Kq((size_t)neq*neq);
  double nu=(double)(mtot+nupsd);
  printf("ddipm: n=%ld groups=%ld rows=%ld blocks=%ld equalities=%ld threads=%d\n",(long)n,(long)ng,(long)mtot,(long)nb,(long)neq,omp_get_max_threads()); fflush(stdout);
  vdd x(n); for(int64_t i=0;i<n;i++) x[i]=dd(x0[i]);
  vector<vdd> s(ng),w(ng),ds(ng),dw(ng),rp(ng),Dg(ng),rc(ng);
  auto Ax=[&](const vdd&v,vector<vdd>&out,bool addc){ for(int64_t gi=0;gi<ng;gi++){ Group&g=G[gi]; out[gi].assign(g.m,dd(0));
      #pragma omp parallel for schedule(static)
      for(int64_t r=0;r<g.m;r++){ dd t=addc?dd(g.cst[r]):dd(0); const double*a=&g.vals[r*g.nc]; for(int64_t j=0;j<g.nc;j++) t+=v[g.cols[j]]*a[j]; out[gi][r]=t; } } };
  auto ATy=[&](const vector<vdd>&y,vdd&out){ out.assign(n,dd(0)); for(int64_t gi=0;gi<ng;gi++){ Group&g=G[gi];
      #pragma omp parallel for schedule(static)
      for(int64_t j=0;j<g.nc;j++){ dd t(0); for(int64_t r=0;r<g.m;r++) t+=y[gi][r]*g.vals[r*g.nc+j]; out[g.cols[j]]+=t; } } };
  Ax(x,s,true); for(int64_t gi=0;gi<ng;gi++){ w[gi].resize(G[gi].m); for(int64_t r=0;r<G[gi].m;r++){ if(!(s[gi][r].hi>0)){ fprintf(stderr,"x0 not strictly feasible (group %ld row %ld: %g)\n",(long)gi,(long)r,s[gi][r].hi); return 3; } w[gi][r]=dd(mu0)/s[gi][r]; } }
  vector<vdd> F(nb),L(nb),Finv(nb),Z(nb),dF(nb),dZ(nb),RZ(nb),dFa(nb),dZa(nb);
  for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size; smat(&x[B[j].off],m,F[j]); L[j]=F[j]; if(!chol(L[j],m)){ fprintf(stderr,"x0 block %ld not PD\n",(long)j); return 3; } cholinv(L[j],m,Z[j]); for(auto&z:Z[j]) z=z*mu0; }
  vdd S((size_t)n*n), rd(n), rhs(n), dx(n), tmpv(n); vector<vdd> tmpg(ng);
  double pobj=0,dobj=0,pres=0,dres=0,mu=0; int it=0; const char*status="maxit"; int nstall=0;
  double bn=1,cn=1; for(auto&g:G) for(double v:g.cst) bn+=v*v; bn=std::sqrt(bn); for(double v:cvec) cn+=v*v; cn=std::sqrt(cn);
  double t0=omp_get_wtime();
  for(it=0;it<maxit;it++){
    for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size; smat(&x[B[j].off],m,F[j]); L[j]=F[j]; if(!chol(L[j],m)){ status="F_not_PD"; goto done; } cholinv(L[j],m,Finv[j]); }
    { vector<vdd> ax(ng); Ax(x,ax,true); for(int64_t gi=0;gi<ng;gi++){ rp[gi].resize(G[gi].m); for(int64_t r=0;r<G[gi].m;r++) rp[gi][r]=ax[gi][r]-s[gi][r]; } }
    ATy(w,tmpv); for(int64_t i=0;i<n;i++) rd[i]=-(dd(cvec[i])+tmpv[i]);
    if(neq>0){
      #pragma omp parallel for schedule(static)
      for(int64_t j=0;j<n;j++){ dd t(0); for(int64_t a=0;a<neq;a++) t+=yq[a]*Em[(size_t)a*n+j]; rd[j]-=t; }
      #pragma omp parallel for schedule(static)
      for(int64_t a=0;a<neq;a++){ dd t(fe[a]); const double*ea=&Em[(size_t)a*n]; for(int64_t j=0;j<n;j++) t-=x[j]*ea[j]; re[a]=t; } }
    for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size,d=m*(m+1)/2; vdd zv(d); svec(Z[j],m,zv.data()); for(int64_t p=0;p<d;p++) rd[B[j].off+p]-=zv[p]; }
    { dd sm(0),po(0),dob(0); for(int64_t gi=0;gi<ng;gi++) for(int64_t r=0;r<G[gi].m;r++){ sm+=s[gi][r]*w[gi][r]; dob+=w[gi][r]*G[gi].cst[r]; }
      for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size; for(int64_t i=0;i<m*m;i++) sm+=F[j][i]*Z[j][i]; }
      for(int64_t a=0;a<neq;a++) dob-=yq[a]*fe[a];
      for(int64_t i=0;i<n;i++) po+=x[i]*cvec[i]; mu=todbl(sm)/nu; pobj=todbl(po); dobj=todbl(dob);
      double a=0,b2=0; for(int64_t gi=0;gi<ng;gi++) for(auto&v:rp[gi]) a+=v.hi*v.hi; for(auto&v:re) a+=v.hi*v.hi; for(auto&v:rd) b2+=v.hi*v.hi; pres=std::sqrt(a)/bn; dres=std::sqrt(b2)/cn; }
    printf("%3d p=%.18f d=%.18f pres=%.1e dres=%.1e mu=%.2e t=%.0fs\n",it,pobj,dobj,pres,dres,mu,omp_get_wtime()-t0); fflush(stdout);
    if(pres<tol&&dres<tol&&fabs(dobj-pobj)<tol*(1+fabs(pobj))){ status="solved"; break; }
    if(mu<mustop){ status="mu_small"; break; }
    // Schur complement
    #pragma omp parallel for schedule(static)
    for(int64_t i=0;i<n*n;i++) S[i]=dd(0);
    for(int64_t gi=0;gi<ng;gi++){ Group&g=G[gi]; int64_t nc=g.nc,m=g.m; Dg[gi].resize(m); for(int64_t r=0;r<m;r++) Dg[gi][r]=w[gi][r]/s[gi][r];
      vector<double> acc_hi((size_t)nc*nc,0.0),acc_lo((size_t)nc*nc,0.0);
      #pragma omp parallel for schedule(dynamic,4)
      for(int64_t i=0;i<nc;i++){ double*ah=&acc_hi[i*nc]; double*al=&acc_lo[i*nc];
        for(int64_t r=0;r<m;r++){ const double*a=&g.vals[r*nc]; double ai=a[i]; if(ai==0.0) continue; dd bi=Dg[gi][r]*ai; double bh=bi.hi,bl=bi.lo;
          for(int64_t j=0;j<=i;j++){ double p=bh*a[j]; double e=fma(bh,a[j],-p)+bl*a[j]; double sh=ah[j]+p; double bb=sh-ah[j]; double er=(ah[j]-(sh-bb))+(p-bb); ah[j]=sh; al[j]+=er+e; } } }
      for(int64_t i=0;i<nc;i++) for(int64_t j=0;j<=i;j++){ dd v=qts(acc_hi[i*nc+j],acc_lo[i*nc+j]); int64_t ci=g.cols[i],cj=g.cols[j]; if(ci>=cj) S[ci*n+cj]+=v; else S[cj*n+ci]+=v; } }
    for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size,d=m*(m+1)/2,off=B[j].off; vector<int64_t> I(d),J(d); vector<double> fq(d); int64_t p=0; for(int64_t c=0;c<m;c++) for(int64_t r=0;r<=c;r++,p++){ I[p]=r; J[p]=c; fq[p]=(r==c)?0.5:0.7071067811865476; }
      const vdd&A=Finv[j]; const vdd&Zm=Z[j];
      #pragma omp parallel for schedule(dynamic,8)
      for(int64_t p1=0;p1<d;p1++) for(int64_t q=0;q<=p1;q++){ int64_t i=I[p1],jj=J[p1],k=I[q],l=J[q];
        dd t=A[jj*m+k]*Zm[l*m+i]+A[jj*m+l]*Zm[k*m+i]+A[i*m+k]*Zm[l*m+jj]+A[i*m+l]*Zm[k*m+jj]
            +Zm[jj*m+k]*A[l*m+i]+Zm[jj*m+l]*A[k*m+i]+Zm[i*m+k]*A[l*m+jj]+Zm[i*m+l]*A[k*m+jj];
        dd fpq=(I[p1]==J[p1]?dd(0.5):dd(1.0)/sq2())*(I[q]==J[q]?dd(0.5):dd(1.0)/sq2());
        S[(off+p1)*n+(off+q)]+=t*fpq*0.5; } }
    // tiny relative diagonal regularisation (exact null directions of free variables, end-game conditioning)
    { double dmax=0; for(int64_t i=0;i<n;i++) dmax=max(dmax,S[i*n+i].hi); for(int64_t i=0;i<n;i++) S[i*n+i]+=dd(regrel*dmax); }
    // Cholesky of S (lower, in place), parallel over rows
    { bool ok=true; for(int64_t j=0;j<n&&ok;j++){ dd sj=S[j*n+j]; const dd*Lj=&S[j*n]; for(int64_t k=0;k<j;k++) sj-=Lj[k]*Lj[k];
        if(!(sj.hi>0)){ ok=false; break; } dd l=sqrt(sj); S[j*n+j]=l; dd il=dd(1.0)/l;
        #pragma omp parallel for schedule(static) if(n-j>64)
        for(int64_t i=j+1;i<n;i++){ dd t=S[i*n+j]; const dd*Li=&S[i*n]; for(int64_t k=0;k<j;k++) t-=Li[k]*Lj[k]; S[i*n+j]=t*il; } }
      if(!ok){ status="schur_fail"; goto done; } }
    {
    auto solveS=[&](vdd&b){ for(int64_t i=0;i<n;i++){ dd t=b[i]; const dd*Li=&S[i*n]; for(int64_t k=0;k<i;k++) t-=Li[k]*b[k]; b[i]=t/Li[i]; }
      for(int64_t i=n-1;i>=0;i--){ dd t=b[i]; for(int64_t k=i+1;k<n;k++) t-=S[k*n+i]*b[k]; b[i]=t/S[i*n+i]; } };
    if(neq>0){ // W = S^-1 E^T (column by column), K = E W, Cholesky of K
      #pragma omp parallel for schedule(dynamic,1)
      for(int64_t a=0;a<neq;a++){ Wq[a].resize(n); const double*ea=&Em[(size_t)a*n]; for(int64_t j=0;j<n;j++) Wq[a][j]=dd(ea[j]); solveS(Wq[a]); }
      #pragma omp parallel for schedule(dynamic,1)
      for(int64_t a=0;a<neq;a++){ const double*ea=&Em[(size_t)a*n]; for(int64_t b=0;b<=a;b++){ dd t(0); const vdd&wb=Wq[b]; for(int64_t j=0;j<n;j++) t+=wb[j]*ea[j]; Kq[a*neq+b]=t; } }
      for(int64_t a=0;a<neq;a++) for(int64_t b=a+1;b<neq;b++) Kq[a*neq+b]=Kq[b*neq+a];
      { double dmax=0; for(int64_t a=0;a<neq;a++) dmax=max(dmax,Kq[a*neq+a].hi); for(int64_t a=0;a<neq;a++) Kq[a*neq+a]+=dd(regrel*dmax); }
      if(!chol(Kq,neq)){ status="eq_schur_fail"; goto done; } }
    auto direction=[&](){ // uses rc, RZ -> dx, ds, dw, dF, dZ
      for(int64_t gi=0;gi<ng;gi++){ tmpg[gi].resize(G[gi].m); for(int64_t r=0;r<G[gi].m;r++) tmpg[gi][r]=rc[gi][r]/s[gi][r]-Dg[gi][r]*rp[gi][r]; }
      ATy(tmpg,rhs); for(int64_t i=0;i<n;i++) rhs[i]-=rd[i];
      for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size,d=m*(m+1)/2; vdd rv(d); svec(RZ[j],m,rv.data()); for(int64_t p=0;p<d;p++) rhs[B[j].off+p]+=rv[p]; }
      dx=rhs; solveS(dx);
      if(neq>0){ // dy = K^-1 (re - E dx),  dx += W dy
        #pragma omp parallel for schedule(static)
        for(int64_t a=0;a<neq;a++){ dd t=re[a]; const double*ea=&Em[(size_t)a*n]; for(int64_t j=0;j<n;j++) t-=dx[j]*ea[j]; dyq[a]=t; }
        for(int64_t i=0;i<neq;i++){ dd t=dyq[i]; for(int64_t k=0;k<i;k++) t-=Kq[i*neq+k]*dyq[k]; dyq[i]=t/Kq[i*neq+i]; }
        for(int64_t i=neq-1;i>=0;i--){ dd t=dyq[i]; for(int64_t k=i+1;k<neq;k++) t-=Kq[k*neq+i]*dyq[k]; dyq[i]=t/Kq[i*neq+i]; }
        #pragma omp parallel for schedule(static)
        for(int64_t j=0;j<n;j++){ dd t(0); for(int64_t a=0;a<neq;a++) t+=Wq[a][j]*dyq[a]; dx[j]+=t; } }
      Ax(dx,ds,false); for(int64_t gi=0;gi<ng;gi++){ dw[gi].resize(G[gi].m); for(int64_t r=0;r<G[gi].m;r++){ ds[gi][r]+=rp[gi][r]; dw[gi][r]=(rc[gi][r]-w[gi][r]*ds[gi][r])/s[gi][r]; } }
      for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size; smat(&dx[B[j].off],m,dF[j]); vdd T1,T2; matmul(Finv[j],dF[j],m,T1); matmul(T1,Z[j],m,T2);
        dZ[j].resize(m*m); for(int64_t a=0;a<m;a++) for(int64_t b=0;b<m;b++) dZ[j][a*m+b]=RZ[j][a*m+b]-(T2[a*m+b]+T2[b*m+a])*0.5; } };
    auto steps=[&](double&ap,double&ad){ ap=1.0; ad=1.0;
      for(int64_t gi=0;gi<ng;gi++) for(int64_t r=0;r<G[gi].m;r++){ if(ds[gi][r].hi<0){ double a=-s[gi][r].hi/ds[gi][r].hi; if(a<ap) ap=a; } if(dw[gi][r].hi<0){ double a=-w[gi][r].hi/dw[gi][r].hi; if(a<ad) ad=a; } }
      for(int64_t j=0;j<nb;j++){ ap=min(ap,maxstep_psd(F[j],dF[j],B[j].size)); ad=min(ad,maxstep_psd(Z[j],dZ[j],B[j].size)); } };
    // predictor
    for(int64_t gi=0;gi<ng;gi++){ rc[gi].resize(G[gi].m); for(int64_t r=0;r<G[gi].m;r++) rc[gi][r]=-(s[gi][r]*w[gi][r]); }
    for(int64_t j=0;j<nb;j++){ RZ[j]=Z[j]; for(auto&z:RZ[j]) z=-z; }
    direction(); double ap,ad; steps(ap,ad);
    dd sm(0); for(int64_t gi=0;gi<ng;gi++) for(int64_t r=0;r<G[gi].m;r++) sm+=(s[gi][r]+ds[gi][r]*ap)*(w[gi][r]+dw[gi][r]*ad);
    for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size; for(int64_t i=0;i<m*m;i++) sm+=(F[j][i]+dF[j][i]*ap)*(Z[j][i]+dZ[j][i]*ad); }
    double muaff=todbl(sm)/nu; double sigma=pow(muaff/mu,3.0); if(sigma>1) sigma=1; if(sigma<1e-8) sigma=1e-8;
    vector<vdd> dsa=ds,dwa=dw; dFa=dF; dZa=dZ;
    for(int64_t gi=0;gi<ng;gi++) for(int64_t r=0;r<G[gi].m;r++) rc[gi][r]=dd(sigma*mu)-s[gi][r]*w[gi][r]-dsa[gi][r]*dwa[gi][r];
    for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size; vdd T1,T2; matmul(Finv[j],dFa[j],m,T1); matmul(T1,dZa[j],m,T2);
      for(int64_t a=0;a<m;a++) for(int64_t b=0;b<m;b++) RZ[j][a*m+b]=Finv[j][a*m+b]*(sigma*mu)-Z[j][a*m+b]-(T2[a*m+b]+T2[b*m+a])*0.5; }
    direction(); steps(ap,ad); ap=min(1.0,stepf*ap); ad=min(1.0,stepf*ad);
    for(int64_t i=0;i<n;i++) x[i]+=dx[i]*ap;
    for(int64_t a=0;a<neq;a++) yq[a]+=dyq[a]*ad;
    for(int64_t gi=0;gi<ng;gi++) for(int64_t r=0;r<G[gi].m;r++){ s[gi][r]+=ds[gi][r]*ap; w[gi][r]+=dw[gi][r]*ad; }
    for(int64_t j=0;j<nb;j++){ int64_t m=B[j].size; for(int64_t a=0;a<m;a++) for(int64_t b=a;b<m;b++){ dd v=(Z[j][a*m+b]+dZ[j][a*m+b]*ad+Z[j][b*m+a]+dZ[j][b*m+a]*ad)*0.5; Z[j][a*m+b]=v; Z[j][b*m+a]=v; } }
    nstall=(min(ap,ad)<1e-6)?nstall+1:0; if(nstall>=4){ status="stalled"; it++; break; }
    }
  }
done:
  printf("STATUS %s iters=%d p=%.18f d=%.18f pres=%.2e dres=%.2e mu=%.3e time=%.1f\n",status,it,pobj,dobj,pres,dres,mu,omp_get_wtime()-t0);
  f=fopen(argv[2],"wb"); for(int64_t i=0;i<n;i++){ fwrite(&x[i].hi,8,1,f); fwrite(&x[i].lo,8,1,f); }
  for(int64_t gi=0;gi<ng;gi++) for(int64_t r=0;r<G[gi].m;r++){ double v=w[gi][r].hi; fwrite(&v,8,1,f); }
  fclose(f); return 0;
}
