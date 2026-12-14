from path import *
from scipy import sparse
def gram(cards,n,m,T,F,s,h):
    # All red-prefix counts, plus membership in h ordered slots
    keys=[(a,k) for a in range(6) for k in range(1<<h) if a+k.bit_count()<=5 and 5-a-k.bit_count()<=n-s-h]
    N=len(keys);ix={k:i for i,k in enumerate(keys)}
    M=np.zeros((N*N,len(F)))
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
        M[:,cols]+=Q@np.vstack([A[-1],*[A.get(q,np.zeros_like(A[-1])) for q in range(4)],-allc])
    M=M.reshape(N,N,-1)
    M[np.arange(N),np.arange(N),:]+=M.sum(axis=1)/(m-1)
    return M
