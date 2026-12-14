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
h=int(sys.argv[1]); r=(24-h+1)//2
lifted="lift" in sys.argv
def liftfloor(n,m,T,F):
    for i,c in enumerate(T):
        tally={}
        for j,g in enumerate(F):
            for t,a in g:
                if t==i:tally.setdefault(j,[]).append(a)
        for b,y in enumerate(c):
            if not y:continue
            missing=sum(x for k,x in enumerate(c) if not b&k)-int(b==0)
            need=(missing+3)//4
            u=[sum((m-3)*a[b]-need*y for a in seq) for seq in tally.values()]
            if min(u)<0:yield ('rent',i,b,need),list(tally),u
def extra(cards,n,m,T,F,s,h):
    # All red-prefix counts, plus membership in h ordered slots
    keys=[(a,k) for a in range(6) for k in range(1<<h) if a+k.bit_count()<=5 and 5-a-k.bit_count()<=n-s-h]
    N=len(keys);ix={k:i for i,k in enumerate(keys)}
    from scipy import sparse
    def fall(a,b):return math.factorial(b)*binom(a,b)
    for i,dims,cols,allc,masks,A in cards:
        codes={b:j for j,b in enumerate(masks)};Z=len(masks)
        ii=[];jj=[];vv=[]
        for b in options(dims,s):
            left=math.prod(binom(t,v) for t,v in zip(dims,b))
            def walk(b,k,u,v,w,l):
                if k==h:
                    row=ix[u]*N+ix[v];j=codes[b]
                    for t in l+[Z-1-j,5*Z]:
                        ii.append(row);jj.append(t);vv.append(w)
                    return
                for q in range(4):
                    if dims[q]>b[q]:
                        walk(tuple(x+(q==r) for r,x in enumerate(b)),k+1,(u[0],u[1]+((q&1)<<k)),(v[0],v[1]+((q>>1)<<k)),w*(dims[q]-b[q]),l+[Z*(q+1)+codes[b]])
            walk(b,0,(b[1]+b[3],0),(b[2]+b[3],0),left,[codes[b]])
        Q=sparse.csr_matrix((vv,(ii,jj)),shape=(N*N,Z*5+1),dtype=float)
        U=Q@np.vstack([A[-1],*[A.get(q,np.zeros_like(A[-1])) for q in range(4)],-allc])
        for j,z in enumerate(U):
            if min(z)>=0:continue
            k,l=divmod(j,N)
            a,b=keys[k];c,d=keys[l]
            yield ("gate",i,a*(1<<h)+b,c*(1<<h)+d),cols,z

def lib(n,m,T,F,Z):
    Ms=list(pair(n,m,T,F))+vectors.matrices(n,m,T,F,12)+guests(n,m,T,F)
    if "tensor" in sys.argv or "allmix" in sys.argv:
        Ms.extend((k,M) for k,M in full.full(n,m,T,F) if max(k[2:])==1 and (sum(k[2:])==2 or "allmix" in sys.argv))
    cards=list(routeslib.pieces(n,m,T,F))
    if h:Ms.append((('panel',r,h),panel.gram(cards,n,m,T,F,r,h)))
    return [(k,M) for k,M in Ms if (not k[0].startswith("v") or ("vector" in sys.argv and k[0]=="v1")) and k[0]!="point" and (k[:2]!=("guest",1) or "one" in sys.argv)],cards if "path" in sys.argv else []
p.library=lib
def test(n,m,rounds=72):
    ts=time.time();T,F=make(n)
    keys,K,scale=build(n,m,T,F)
    if lifted or "gate" in sys.argv:
        more=list(liftfloor(n,m,T,F)) if lifted else []
        if "gate" in sys.argv:more+=list(extra(list(routeslib.pieces(n,m,T,F)),n,m,T,F,r,h))
        keys=list(keys)+[t[0] for t in more]
        M=np.zeros((len(more),len(F)))
        for j,(_,idx,v) in enumerate(more):M[j,idx]=v
        K=sp.vstack([K,sp.csr_matrix(M)])
        scale=np.r_[scale,np.abs(M).max(axis=1)]
    A=sp.diags(1/scale)@K;A=sp.diags([int(k[0]!="point" or "point" in sys.argv) for k in keys])@A
    Z=basis(n,m,T,F)
    Ms,routes=lib(n,m,T,F,Z)
    os.chdir(out); print("ready",time.time()-ts,flush=True)
    for k in range(len(Ms)):
        tag,M=Ms[k]
        M=(M+M.transpose(1,0,2))/2
        Ms[k]=tag,M/abs(M).max()

    B={}
    active=np.array([i for i in range(0,len(keys),45) if keys[i][0]!="point" or "point" in sys.argv])
    if 'warm' in sys.argv:
        kk={k:j for j,k in enumerate(keys)}
        im=dict(Ms)
        active=set(active)
        for line,wg in json.loads((base/'review/four/cert-24-40.json').read_text())[2]:
            key=tuple(line)
            if key in kk and (key[0]!="point" or "point" in sys.argv):active.add(kk[key]); continue
            if key[0]=='path':
                for item in routes:
                    if item[0]!=key[1]:continue
                    b=list(key[2:6]);bs=[item[4].index(tuple(b))]
                    for q in key[6:]:
                        b[q]+=1;bs.append(item[4].index(tuple(b)))
                    B[('path',item[0],*bs)]=routeslib.cost(item,bs,len(F))
            else:
                j=6 if key[0] in ('pair','higher') else 3
                if key[:j] in im:
                    z=np.array(key[j:],dtype=float)
                    t=np.einsum('i,j,ijk->k',z,z,im[key[:j]])
                    B[key]=t/abs(t).max()
        active=np.array(sorted(active))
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
if __name__=='__main__':test(24,40,int(os.environ.get("ROUNDS",100)))
