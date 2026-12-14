"""Optional discovery: shortest paths through the four cell counts."""
from lift import *
from collections import defaultdict
import numpy as np
def pieces(n,m,T,F):
    rows=defaultdict(list)
    for j,g in enumerate(F):
        k,a=g[0]
        c=tuple(x-y for x,y in zip(T[k],a))+a
        for p in P:
            y=tuple(c[v] for v in rename(p))
            rows[sum(y[3::4])].append((j,tuple(x+t for x,t in zip(y[4:8],y[12:16])),tuple(y[8:12]),tuple(y[12:16])))
    def fall(a,b):return math.factorial(b)*binom(a,b)
    for i,terms in rows.items():
        sizes=(n-10+i,5-i,5-i,i)
        js,g,h,z=zip(*terms)
        jj=np.argsort(js);cols,idx=np.unique(np.array(js)[jj],return_index=True)
        def agg(v):return np.add.reduceat(v[jj],idx)
        allc=agg(np.ones(len(js)))
        masks=[tuple(map(int,b)) for b in product(*(range(t+1) for t in sizes))]
        costs=defaultdict(lambda:defaultdict(lambda:np.zeros(len(js))))
        c0=defaultdict(lambda:np.zeros(len(js)))
        E=(0,5-i,0,i);D=(0,0,5-i,i)
        for j,(gg,hh,zz) in enumerate(zip(g,h,z)):
            c0[gg][j]+=m-2
            for b in [E,D]:c0[b][j]+=1
            def add(a,b,t,w):
                if sum(t)!=1:return
                q=t.index(1)
                u=tuple(x-y for x,y in zip(a,t));v=tuple(x-y for x,y in zip(b,t))
                costs[q][u,v][j]+=w
            add(gg,tuple(x+y for x,y in zip(hh,zz)),zz,(m-2)*(m-3))
            for b in [E,D]:
                t=tuple(x if y else 0 for x,y in zip(gg,b))
                add(b,gg,t,m-2);add(gg,b,t,m-2)
            add(E,D,(0,0,0,i),1);add(D,E,(0,0,0,i),1)
        M={}
        for q,group in [(-1,c0)]+list(costs.items()):
            aa=[];bb=[]
            for key,v in group.items():
                x,y=(key,(0,)*4) if q<0 else key
                W=1.
                for d,k in enumerate(sizes):
                    den=fall(k,x[d]+y[d]+(q==d))
                    W=W*np.array([fall(b[d],x[d])*fall(k-b[d]-(q==d),y[d])/den if b[d]+(q==d)<=k else 0 for b in masks])
                aa.append(W);bb.append(agg(v))
            M[q]=np.array(aa).T@np.array(bb)
        yield i,sizes,cols,allc,masks,M
def opt(item,x):
    i,sizes,cols,allc,masks,M=item
    mass=allc@x[cols]
    if mass<1e-10:return 5,None
    r={q:A@x[cols]/mass for q,A in M.items()}
    D={};best=(100.,())
    for k,b in enumerate(masks):
        cost=r[-1][k];path=(k,)
        for q in range(4):
            if b[q] and q in M:
                t,p=D[tuple(z-(d==q) for d,z in enumerate(b))]
                y=t+r[q][p[-1]]
                if y<cost:cost=y;path=p+(k,)
        D[b]=(cost,path)
        best=min(best,(cost+r[-1][-1-k],path))
    return best
def cost(item,b,N):
    i,sizes,cols,allc,masks,M=item
    u=M[-1][b[0]]+M[-1][-1-b[-1]]-allc
    for k,l in zip(b,b[1:]):
        q=next(d for d in range(4) if masks[k][d]!=masks[l][d])
        u+=M[q][k]
    v=np.zeros(N);v[cols]=u
    return v/max(abs(v))
