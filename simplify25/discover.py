import os,sys
from pathlib import Path
# Optional discovery, not part of verification. Run in a fresh scratch directory.
base=Path(__file__).resolve().parents[1]
out=Path.cwd()
if any(out.iterdir()): raise RuntimeError('Use an empty directory for discovery')
os.chdir(base/'review/search')
sys.path.insert(0,os.getcwd())
import pair as p
from pair import *
def lib(n,m,T,F,Z):
    Ms=list(pair(n,m,T,F))+vectors.matrices(n,m,T,F,12)+guests(n,m,T,F)
    cards=list(routeslib.pieces(n,m,T,F))
    Ms.append((('panel',11,3),panel.gram(cards,n,m,T,F,11,3)))
    return [(k,M) for k,M in Ms if not k[0].startswith("v") and k[0]!="point" and k[:2]!=("guest",1)],[]
p.library=lib
def test(n,m,rounds=72):
    ts=time.time();T,F=make(n)
    keys,K,scale=build(n,m,T,F)
    A=sp.diags(1/scale)@K;A=sp.diags([int(k[0]!="point") for k in keys])@A
    Z=basis(n,m,T,F)
    Ms,routes=lib(n,m,T,F,Z)
    os.chdir(out); print("ready",time.time()-ts,flush=True)
    for k in range(len(Ms)):
        tag,M=Ms[k]
        M=(M+M.transpose(1,0,2))/2
        Ms[k]=tag,M/abs(M).max()

    B={}
    active=np.array([i for i in range(0,len(keys),45) if keys[i][0]!="point"])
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
        np.savetxt(f'restrictedx{n}-{m}.txt',x)
if __name__=='__main__':test(25,40)
