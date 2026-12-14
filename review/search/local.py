import sys
sys.path.insert(0,"../shells")
from find import *
import weights as w
from collections import defaultdict
def counts(c):
    return tuple(sum(q for j,q in enumerate(c) if j&k==k) for k in (3,5,6,7))
def named(F):
    for i,g in enumerate(F):
        a,b=g[0]
        c=tuple(x-y for x,y in zip(TR[a],b))+b
        for p in P:
            y=tuple(c[v] for v in rename(p))
            d=tuple(x+y for x,y in zip(y,y[8:]))
            yield i,d,y[8:]
def matrices(n,m,T,F,s):
    global TR
    TR=T
    samples=defaultdict(list)
    for i,c,a in named(F):samples[c].append((i,a))
    C=np.array([[binom(i,j) for j in range(n+1)] for i in range(n+1)])
    out={};ix={}
    for e in range(1,5):
        cells=(e,5-e,s-e,n-5-s+e)
        L=[(v[0]+v[1],v[0]+v[2],v[0]) for v in options(cells,5) if v!=(e,5-e,0,0)]
        ix[e]={k:i for i,k in enumerate(L)}
        out[e]=np.zeros((len(L),len(L),len(F)))
    for c,terms in samples.items():
        u,v,t,h=counts(c)
        ys=list(set(a for i,a in terms))
        D=defaultdict(list)
        for i,a in terms:D[ys.index(a)].append(i)
        B=np.array(options(c,s))
        W=C[c,B].prod(axis=1)
        E=B[:,1::2].sum(axis=1);f=B[:,[2,3,6,7]].sum(axis=1);g=B[:,4:].sum(axis=1)
        ef=B[:,3]+B[:,7];eg=B[:,5]+B[:,7]
        N=np.zeros((len(B),len(ys)),dtype=np.int64)
        for cred in (B,np.array(c)-B):
            acc=1
            for j,r in enumerate((c-np.array(ys)).T):
                if c[j]:acc=acc*C[r[None,:],cred[:,j,None]]
            N+=acc
        N*=(m-3)
        N+=((np.isin(f,[0,5]).astype(int)+np.isin(g,[0,5])-1)*W)[:,None]
        for e in ix:
            ids=np.where(E==e)[0]
            if len(ids)==0:continue
            x=np.array([ix[e][u,f[r],ef[r]] for r in ids]);y=np.array([ix[e][v,g[r],eg[r]] for r in ids])
            for j,ii in D.items():
                # repeated positions summed by add.at
                a=N[ids,j]
                np.add.at(out[e],(x[:,None],y[:,None],ii),a[:,None]*(m-2))
                np.add.at(out[e],(x[:,None],x[:,None],ii),a[:,None])
    return [(('local',s,e),A) for e,A in out.items()]
def basis(n,m,T,F):
    global TR
    TR=T
    W=w.types(n)
    Z=np.zeros((len(T),len(F)))
    for i,g in enumerate(F):
        for r,a in g:
            t=counts(T[r])
            Z[W.index(t),i]+=1/sum(q==t for q in w.orders(t))
    print(Z.sum(axis=0).min(),Z.sum(axis=0).max());assert np.allclose(Z.sum(axis=0),4)
    return Z
def other(n,m,T,F,Z,s):
    for u,v,I in w.squares(n,s or 5):
        M=np.zeros((len(I),len(I),len(T)))
        for ix,q in enumerate(w.types(n)):
            for t in w.orders(q):
                for (x,y),z in w.matrix(n,m,s,u,v,t).items():M[I.index(x),I.index(y),ix]+=float(z)
        if abs(M).max()>0:yield ('old',s,u,v),M@Z
def guests(n,m,T,F):
    if n<=21:return []
    global TR
    TR=T
    # One row E, target set S of size 1 or 2; let every remaining row J
    # have weight according to its occupancy of the E,S cells.
    out={};ix={}
    for s in (1,2):
        for e in range(s+1):
            cells=(e,5-e,s-e,n-5-s+e)
            L=[v for v in options(cells,5) if v!=(e,5-e,0,0)]
            ix[s,e]={k:i for i,k in enumerate(L)}
            out[s,e]=np.zeros((len(L),len(L),len(F)))
    for j,c,a in named(F):
        u,v,t,h=counts(c)
        for s in (1,2):
            for b in options(c,s):
                e=sum(b[1::2]);f=b[2]+b[3]+b[6]+b[7];g=sum(b[4:])
                p=b[3]+b[7];q=b[5]+b[7]
                x=ix[s,e][p,u-p,f-p,5-u-f+p];y=ix[s,e][q,v-q,g-q,5-v-g+q]
                W=w.ways(c,b)
                N=w.ways(a,b)*(m-3)+W*((e==s)+(f==s)+(g==s)-((n+2)//4 if s==1 else 1))
                M=out[s,e]
                M[x,y,j]+=N*(m-2);M[x,x,j]+=N
    return [(('guest',s,e),A) for (s,e),A in out.items()]
