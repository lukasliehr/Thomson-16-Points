// Experimental angular-order propagation on closed rows.
bool ringValid(const Graph&g){
    int miss=0; M pent=0;
    EACH(i,g.c){
        M s=g.a[i]; int d=cnt(s);
        if(d>6)return false;
        int nedge=0;
        M add[16]={};
        EACH(x,s)nedge+=cnt(g.a[x]&s&low(x));
        EACH(v,g.all()^(s|bit(i))){
            M both=g.a[v]&s;
            if(cnt(both)!=2)continue;
            int x=first(both);int y=first(both^bit(x));
            if(g.a[x]&bit(y))continue;
            add[x]|=bit(y);add[y]|=bit(x);
        }
        int skipped=2;M special=0;
        M p[6];int t=0;
        EACH(x,s)p[t++]=x;
        do{
            if(p[1]>p[d-1])continue;
            int count=0; M pa=0;
            for(int j=0;j<d&&count<skipped;j++){
                int x=p[j],y=p[(j+1)%d];
                M link=g.a[x]&s;
                if(mode&128)link|=add[x];
                if(link&~(bit(y)|bit(p[j?j-1:d-1]))){count=2;break;}
                if(g.a[x]&bit(y))continue;
                if((g.a[x]&g.a[y]&~(s|bit(i))))continue;
                if(!((bit(x)|bit(y))&g.c))continue;
                count++;pa=bit(x)|bit(y)|bit(i);
            }
            if(count<skipped)skipped=count,special=pa;
            if(!skipped)break;
        }while(next_permutation(p+1,p+d));
        if(skipped>1)return false;
        miss+=skipped;
        if(miss>5)return false;
    }
    return true;
}
