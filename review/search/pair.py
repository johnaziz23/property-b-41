import full, vectors
import panel
import path as routeslib
import local as L
from local import *
def split(t):return (t[3],t[1],t[2],t[0])
def pair(n,m,T,F):
    L.TR=T
    blocks={}
    for i in range(5):
        cells=w.cells(n,i)
        cols=[a for a in options(cells,5) if a not in ((i,5-i,0,0),(i,0,5-i,0))]
        for ds in [(0,0,0,0)]+[tuple(int(j==l) for j in range(4)) for l in range(4)]:
            good=[a for a in cols if all(min(q,r-q)>=d for q,r,d in zip(a,cells,ds))]
            if not good:continue
            blocks[i,ds]=({a:k for k,a in enumerate(good)},np.zeros((len(good),len(good),len(F))))
    for j,c,a in L.named(F):
        i=sum(c[3::4]);b=split(c[4:]);d=split(tuple(x+y for x,y in zip(a,a[4:])));h=split(a[4:])
        for l in [-1,0,1,2,3]:
            ds=tuple(int(k==l) for k in range(4))
            if (i,ds) not in blocks:continue
            ix,M=blocks[i,ds]
            if b not in ix:continue
            r=ix[b]
            s=w.cells(n,i)[l]
            M[r,r,j]+=(s*b[l]-b[l]**2 if l>=0 else 1)
            if d in ix:M[r,ix[d],j]+=(m-3)*(s*h[l]-b[l]*d[l] if l>=0 else 1)
    for (i,ds),(ix,M) in blocks.items():yield ('pair',i,*ds),M
def library(n,m,T,F,Z):
    style=(vectors.matrices(n,m,T,F,n//2)+list(full.full(n,m,T,F)) if n==24 else matrices(n,m,T,F,n//2))
    Ms=list(pair(n,m,T,F))+style+[t for t in other(n,m,T,F,Z,n//2) if t[0][2:]==(0,0)]+guests(n,m,T,F)

    routes=list(routeslib.pieces(n,m,T,F)) if n<=25 else []
    if 22<=n<=25:
        h=3 if n%2 else 4
        s=(n-h)//2
        Ms.append((('panel',s,h),panel.gram(routes,n,m,T,F,s,h)))
    return Ms,routes

def test(n,m,rounds=150):
    ts=time.time();T,F=make(n)
    keys,K,scale=build(n,m,T,F)
    A=sp.diags(1/scale)@K
    Z=basis(n,m,T,F)
    Ms,routes=library(n,m,T,F,Z)
    for k in range(len(Ms)):
        tag,M=Ms[k]
        M=(M+M.transpose(1,0,2))/2
        Ms[k]=tag,M/abs(M).max()

    B={}
    active=np.arange(0,A.shape[0],45)
    for it in range(rounds):
        D=sp.vstack([A[active],sp.csr_matrix(np.array(list(B.values())).reshape(-1,len(F)))])
        obj=np.r_[np.zeros(len(F)),1]
        y=linprog(obj,A_ub=sp.hstack((-D,-np.ones((D.shape[0],1)))),b_ub=np.zeros(D.shape[0]),A_eq=[np.r_[np.ones(len(F)),0]],b_eq=[1],bounds=[(0,None)]*len(F)+[(None,None)],method='highs-ipm')
        if not y.success:print(y.message);return
        if it%10==0:
            stats={}
            for k,c in zip([keys[j] for j in active]+list(B),-y.ineqlin.marginals):
                stats[k[0]]=stats.get(k[0],0)+float(c)
            print({k:round(v,4) for k,v in stats.items()})
        print(it,len(active),len(B),y.fun,round(time.time()-ts,3),flush=True)
        if y.fun>1e-8:
            cert=[]
            for c,wgt in zip([keys[j] for j in active]+list(B),-y.ineqlin.marginals):
                if wgt>1e-10:cert.append((c,wgt))
            print('PROOF?',len(cert));json.dump(cert,open(f'prov-{n}-{m}.json','w'));return
        x=y.x[:-1]; b=A@x
        Q=np.where(b< -1.e-7)[0]
        if len(Q)>190:Q=Q[np.argsort(b[Q])[:190]]
        if it%2==1:
            B={k:v for k,v in zip(B,B.values()) if k[0] in ('disjoint','path') or v@x < -y.fun+1.e-8}
            active=active[y.ineqlin.residual[:len(active)]<1e-8]
        active=np.union1d(active,Q)
        errs=0; worst=0
        for item in routes:
            a,b=routeslib.opt(item,x)
            if a<1-1e-8:
                B[('path',item[0],*b)]=routeslib.cost(item,b,len(F))
                errs+=1
        for key,M in Ms:
            ev,V=np.linalg.eigh(M@x)
            for e,z in zip(ev,V.T):
                if e>=-1.e-8:continue
                nums=np.rint(10**5*z).astype(int)
                a=np.einsum('i,j,ijk->k',nums/1.e5,nums/1.e5,M)
                a/=max(abs(a)); worst=min(worst,a@x)
                B[(*key,*map(int,nums))]=a;errs+=1
        if not errs and not len(Q):print('feasible');return
        if len(B)>800:
            B={k:val for k,val in B.items() if k[0] in ('disjoint','path') or val@x<max(1.e-6,-y.fun*1.7)}
        np.savetxt(f'x{n}-{m}.txt',x)
if __name__=='__main__':test(*map(int,sys.argv[1:]))
