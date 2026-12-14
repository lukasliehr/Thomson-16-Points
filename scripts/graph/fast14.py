"""Condense old 96-bit terminal tickets for N16.Graph.Tail.fastCheck.

Call pack(count, t) with t the old little-endian integer. Return the new
count and a new integer with 73-bit slots. A 56-bit routing is inverted by
reversing its seven bytes because all seven layers are involutions and the
sequence of switch distances is palindromic. The checker validates each
compressed ticket against all lanes it purports to cover.
"""

def condense(data):
    assert len(data)%12==0
    z={}
    for i in range(0,len(data),12):
        c=int.from_bytes(data[i+7:i+10],'little')&131071
        t=int.from_bytes(data[i:i+7],'big')|(c<<56)
        z[t]=None
    return len(z),sum(t<<(73*j)for j,t in enumerate(z))

def pack(count,t):
    if not count:return 0,0
    return condense(t.to_bytes(count*12,'little'))

def bench(n,offset,mode,cut):
    import check14,subprocess
    count=[0]
    def summarized(a,m,nt,data):
        import os
        if os.getenv('THIN'):
            from thin14 import pack
            t,b=pack(len(m),sum(x<<(16*i)for i,x in enumerate(m)),nt,int.from_bytes(data,'little'))
        else:t,b=condense(data)
        count[0]+=t
        return show(a,m,t,b.to_bytes((73*t+7)//8,'little'))
    show=check14.summarize
    check14.summarize=summarized
    raw=check14.sample(n,offset,mode,cut).replace('N16.Graph.Tail.Check','N16.Graph.Tail.Fast').replace('check complete','fastCheck complete')
    print('compressed',count[0],flush=True)
    path=check14.ROOT/'LeanCode/N16/Graph/Tail/Bench.lean'
    path.write_text(raw)
    subprocess.run(['rsync','-a',str(path),'worldstream:Thomson-16-Points/LeanCode/N16/Graph/Tail/'],check=True)
    subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=2; /usr/bin/time -f "%e sec %U CPU %M kB" nice -n19 lake env lean LeanCode/N16/Graph/Tail/Bench.lean'],check=True)
if __name__=='__main__':
    import sys
    args=[20,0,'any',25]
    for i,x in enumerate(sys.argv[1:]):args[i]=x if i==2 else int(x)
    bench(*args)
