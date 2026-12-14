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
        for l in range(-1,4):out[e,l]=np.zeros((len(L),len(L),len(F)))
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
            cells=(e,5-e,s-e,n-5-s+e)
            xx=[ef[ids],u-ef[ids],f[ids]-ef[ids],5-u-f[ids]+ef[ids]]
            yy=[eg[ids],v-eg[ids],g[ids]-eg[ids],5-v-g[ids]+eg[ids]]
            hh=[B[ids,7],h-B[ids,7],B[ids,6],t-h-B[ids,6]]
            jj,kk=zip(*[(j,k) for j,ii in D.items() for k in ii])
            A=N[ids,:][:,jj]
            for l in range(-1,4):
                if l>=0 and cells[l]<=1:continue
                cross=1 if l<0 else (cells[l]*hh[l]-xx[l]*yy[l])[:,None]
                norm=1 if l<0 else (xx[l]*(cells[l]-xx[l]))[:,None]
                np.add.at(out[e,l],(x[:,None],y[:,None],kk),A*(m-2)*cross)
                np.add.at(out[e,l],(x[:,None],x[:,None],kk),A*norm)
    return [(('local' if l<0 else f'v{l}',s,e),A) for (e,l),A in out.items() if abs(A).max()]
