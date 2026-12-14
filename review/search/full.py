import local as L
from local import *
def full(n,m,T,F):
    L.TR=T
    for i in range(5):
        c=w.cells(n,i)
        elements=[a for a in options(c,5) if a not in ((i,5-i,0,0),(i,0,5-i,0))]
        def cc(b):return b[3],b[1],b[2],b[0]
        sample=[]
        if i==0:
            rows=defaultdict(list)
            for j,b,a in named(F):
                rows[b[3]+b[7]].append((j,cc(b[4:]),cc(tuple(x+y for x,y in zip(a,a[4:]))),cc(a[4:])))
        for ds in product(*(range(min(k//2,5)+1) for k in c)):
            if not 2<=sum(ds)<=5:continue
            good=[a for a in elements if all(min(q,r-q)>=d for q,r,d in zip(a,c,ds))]
            if not good:continue
            ix={a:k for k,a in enumerate(good)}
            @lru_cache(None)
            def moment(a,b,l):
                return float(math.prod(w.moment(k,x,y,t,u) for k,x,y,t,u in zip(c,a,b,l,ds) if u))
            M=np.zeros((len(ix),len(ix),len(F)))
            for j,x,y,z in rows[i]:
                if x not in ix:continue
                M[ix[x],ix[x],j]+=moment(x,x,x)
                if y in ix:M[ix[x],ix[y],j]+=(m-3)*moment(x,y,z)
            yield ('higher',i,*ds),M
