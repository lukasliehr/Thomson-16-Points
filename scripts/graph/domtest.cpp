int mode;
bool emptyPair(const Graph&g,M u){
    if(cnt(u)<2)return false;
    EACH(i,u)if((u&low(i))&~g.a[i])return true;
    return false;
}
bool independent(const Graph&g,M x){
    if(cnt(x)<3)return false;
    EACH(i,x)if(emptyPair(g,x&low(i)&~g.a[i]))return true;
    return false;
}
bool invalid(const Graph&g,M a){
    EACH(i,g.all()^a)if(independent(g,g.a[i]&a))return true;
    EACH(i,a)EACH(j,a&low(i)&~g.a[i])
        if(emptyPair(g,g.a[i]&g.a[j]&~a))return true;
    return false;
}
bool combo(const Graph&g,M cs){
    if(cnt(cs)<3)return true;
    if(cnt(cs)>3)return false;
    int total=0;EACH(i,cs)total+=cnt(g.a[i]&cs);
    return total==4;
}
bool strongpair(const Graph&g){
    EACH(i,g.all())EACH(j,low(i)&~g.a[i])
        if(!combo(g,g.a[i]&g.a[j]))return false;
    return true;
}
//SPLIT
bool valid(const Graph& g){
    if((mode&64)&&!ringValid(g))return false;
    if((mode&32)&&!strongpair(g))return false;

    if((mode&4)&&g.n<16&&db.test(g,true))return false;
    if(!(mode&1))return true;
    EACH(i,g.all())EACH(j,low(i)&~g.a[i])
        if(independent(g,g.a[i]&g.a[j]))return false;
    return true;
}
bool accept(Graph&g,M a){
    if(mode&32){
        EACH(i,g.all()^a)if(!combo(g,g.a[i]&a))return false;
        EACH(i,a)EACH(j,a&low(i)&~g.a[i]){
            M ss=g.a[i]&g.a[j];
            if(cnt(ss)<2)continue;
            if(cnt(ss)>2)return false;
            if(cnt(ss&a)+!!(g.a[first(ss)]&ss)!=2)return false;
        }
    }
    if((mode&1)&&invalid(g,a))return false;
    if(((mode&2)&&g.n==11)||((mode&8)&&g.n==12)||((mode&16)&&g.n==13)){
        g.add(a);
        bool good=!db.test(g,true);
        g.pop();
        if(!good)return false;
    }
    return true;
}
