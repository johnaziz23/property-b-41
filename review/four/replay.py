"""Check four-row certificates by integers and fractions, without an LP solver."""
import json,sys
from itertools import permutations
from collections import defaultdict, Counter
from math import comb, factorial, prod
from pathlib import Path
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'shells'))
from weights import moment, C, ways, types, orders, val, cells, sets
if not __debug__: raise RuntimeError("Assertions must be enabled")
def patterns(n):
    """All ordered quadruples modulo permuting points, then quotient by S4."""
    maps=[tuple(sum(((i>>v)&1)<<j for j,v in enumerate(p)) for i in range(16))
          for p in permutations(range(4))]
    seen=set()
    for t in types(n):
        i,j,k,h=t
        c=(n-15+i+j+k-h,5-i-j+h,5-i-k+h,i-h,5-j-k+h,j-h,k-h,h)
        assert sum(c)==n and min(c)>=0
        for a in sets(c,5):
            if any(sum(a[r] for r in range(8) if r&v)==5 for v in [1,2,4]):continue
            u=tuple(x-y for x,y in zip(c,a))+a
            if u in seen:continue
            orbit=[tuple(u[r] for r in mp) for mp in maps]
            seen.update(orbit)
            yield orbit
def sizes(c):
    return tuple(sum(v for r,v in enumerate(c) if r&j==j) for j in [3,5,6,7])
def quad(x):return (x[3],x[1],x[2],x[0])
def mono(x):return x in (0,5)
def pairs(r,q):return zip(r,q)
choose=[[comb(i,j) for j in range(29)] for i in range(29)]
def both(r,c,b):
    red=blue=1
    for t,x,y in zip(r,c,b):
        red*=choose[t][x-y] if x>=y else 0
        blue*=choose[t][y]
        if not red and not blue:break
    return red+blue
def shapes(c):
    return [a for a in sets(c,5) if a not in ((c[0],c[1],0,0),(c[0],0,c[2],0))]
def verify(path, ledger=None):
    n,m,proof=json.loads(Path(path).read_text())
    assert 21<=n<=28 and type(m)==int and m==40
    T=types(n);assert len(T)==44
    probes=defaultdict(list);old=defaultdict(int);root=defaultdict(int);loc=defaultdict(int)
    higher=defaultdict(list);vector=defaultdict(dict)
    extra=defaultdict(list);paths=defaultdict(list);panels=[]
    for key,w in proof:
        kind,*p=key
        assert type(w)==int and w>0 and all(type(j)==int for j in p)
        if kind=='old':
            assert p[:3]==[n//2,0,0]
            for t in T:
                for u in set(orders(t)):old[u]+=w*val(n,m,('sq',*p),u)
        elif kind=='panel':
            s,h,*z=p
            assert h in (3,4) and 2*s+h==n
            keys=[(a,b) for a in range(6) for b in range(1<<h) if 0<=5-a-bin(b).count('1')<=s]
            assert len(keys)==len(z)
            panels.append((s,h,dict(zip(keys,z)),w))
        elif kind=='path':
            i,*args=p;start=tuple(args[:4]);steps=args[4:]
            assert 0<=i<5 and len(start)==4 and min(start)>=0 and all(q in range(4) for q in steps)
            dims=(n-10+i,5-i,5-i,i)
            assert all(start[q]+steps.count(q)<=dims[q] for q in range(4))
            paths[i].append((start,steps,w))
        elif kind=='higher':
            i,*q=p;ds=tuple(q[:4]);z=q[4:]
            assert i in range(5) and len(ds)==4 and min(ds)>=0 and 2<=sum(ds)<=5
            d=cells(n,i)
            good=[v for v in shapes(d) if all(j<=min(x,a-x) for x,a,j in zip(v,d,ds))]
            assert len(good)==len(z)>0
            higher[i].append((ds,dict(zip(good,z)),w))
        elif kind=='pair':
            i,*q=p;ds=q[:4];z=q[4:]
            assert i in range(5) and min(ds)>=0 and sum(ds)<=1
            l=ds.index(1) if sum(ds) else -1
            s=cells(n,i)
            good=[v for v in shapes(s) if l<0 or 0<v[l]<s[l]]
            assert len(good)==len(z)
            for x,b in zip(good,z):
                for y,d in zip(good,z):
                    root[i,l,x,y]+=w*b*d
        elif kind in ('local','guest','v0','v1','v2','v3','g0','g1','g2','g3'):
            s,e,*z=p
            if kind=='local' or kind[0]=='v':assert 1<=e<=4 and s==n//2
            else:assert n>=22 and s in (1,2) and 0<=e<=s
            good=[(v[0]+v[1],v[0]+v[2],v[0]) for v in sets((e,5-e,s-e,n-5-s+e),5) if v!=(e,5-e,0,0)]
            assert len(good)==len(z)
            if len(kind)==2:
                l=int(kind[1])
                V=vector[s,e].setdefault(l,Counter())
                for x,b in zip(good,z):
                    for y,d in zip(good,z):V[x,y]+=w*b*d
            else:
                for x,b in zip(good,z):
                    for y,d in zip(good,z):loc[s,e,x,y]+=w*b*d
        elif kind in ('point','both'):
            j,*target=p
            assert 22<=n<=28 and m==40 and 0<=j<len(T)
            assert all(0<=i<8 for i in target)
            if kind=='point':assert len(target)==1
            else:assert len(target)==2 and (target[0]&target[1])==0
            extra[T[j]].append((target,w))
        elif kind in ('c','b'):
            j,*b=p
            assert 0<=j<len(T) and len(b)==8
            probes[T[j]].append((kind,tuple(b),w))
        else:raise ValueError(kind)
    @lru_cache(20000)
    def terms(c):
        t=sizes(c)
        i,j,k,h=t
        D=defaultdict(int);constant=0
        for kind,b,w in probes[t]:
            u=ways(c,b)
            assert u>0
            if kind=='c':
                assert all(not mono(sum(q for r,q in enumerate(b) if r&v)) for v in (1,2,4))
                D[b]+=w*(m-3);constant-=w*u
            else:
                assert sum(b)==5
                constant+=w*u
        def price(s,e,f,g,x,y,b):
            w=(m-2)*loc.get((s,e,x,y),0)+loc.get((s,e,x,x),0)
            for l,D in vector.get((s,e),{}).items():
                d=(e,5-e,s-e,n-5-s+e)[l]
                u=(x[2],i-x[2],f-x[2],5-i-f+x[2])[l]
                v=(y[2],j-y[2],g-y[2],5-j-g+y[2])[l]
                p=(b[7],h-b[7],b[6],k-h-b[6])[l]
                w+=D[x,x]*u*(d-u)+(m-2)*D[x,y]*(p*d-u*v)
            return w
        if loc or vector:
            for b in sets(c,n//2):
                e,f,g=[sum(q for r,q in enumerate(b) if r&v) for v in (1,2,4)]
                if mono(e):continue
                x=(i,f,b[3]+b[7]);y=(j,g,b[5]+b[7])
                p=price(n//2,e,f,g,x,y,b)
                if p:
                    D[b]+=p*(m-3)
                    constant+=p*(mono(f)+mono(g)-1)*ways(c,b)
        P=[]
        for size in (1,2):
            for b in sets(c,size):
                e,f,g=[sum(q for r,q in enumerate(b) if r&v) for v in (1,2,4)]
                x=(i,f,b[3]+b[7]);y=(j,g,b[5]+b[7])
                p=price(size,e,f,g,x,y,b)
                if p:
                    P.append((b,p*(m-3)))
                    constant+=p*((e==size)+(f==size)+(g==size)-((n+2)//4 if size==1 else 1))*ways(c,b)
        return constant,list(D.items()),P
    # Group the signed contributions of all cell words by their two
    # endpoint sizes and by individual steps. Count actual permutations.
    from itertools import product
    starts=defaultdict(Counter);cross=defaultdict(Counter);base=Counter()
    def multi(b):return factorial(sum(b))//prod(map(factorial,b))
    for s,h,z,w in panels:
        for i in range(5):
            D=(n-10+i,5-i,5-i,i)
            for word in product(range(4),repeat=h):
                room=tuple(D[j]-word.count(j) for j in range(4))
                if min(room)<0:continue
                eb,fb=(sum((1<<j) for j,q in enumerate(word) if q&flag) for flag in (1,2))
                for b in sets(room,s):
                    end=tuple(d-y for d,y in zip(room,b))
                    x=z[b[1]+b[3],eb];y=z[b[2]+b[3],fb]
                    mult=w*x*(x+(m-1)*y)*multi(b)*multi(end)
                    if not mult:continue
                    base[i]-=mult*prod(map(factorial,D))
                    starts[i][b]+=mult;starts[i][end]+=mult
                    before=list(b)
                    for q in word:
                        cross[i,q][tuple(before)]+=mult
                        before[q]+=1
    @lru_cache(None)
    def pend(i,r):
        D=(n-10+i,5-i,5-i,i)
        return sum(w*prod(C(y,k)*factorial(k)*factorial(d-k) for d,k,y in zip(D,r,b)) for b,w in starts[i].items())
    @lru_cache(None)
    def pstep(i,r,t,u):
        if sum(u)!=1:return 0
        D=(n-10+i,5-i,5-i,i)
        k=prod(factorial(d-x-y+v)*factorial(x-v)*factorial(y-v) for d,x,y,v in zip(D,r,t,u))
        return k*sum(w*prod(C(a,x-v)*C(d-a-v,y-v) for d,x,y,v,a in zip(D,r,t,u,b)) for b,w in cross[i,u.index(1)].items())
    @lru_cache(None)
    def route_score(i,g,h,t):
        # Number of permutations within cells satisfying positional requirements.
        dims=(n-10+i,5-i,5-i,i)
        A=(0,5-i,0,i);B=(0,0,5-i,i)
        zero=(0,0,0,0)
        def fall(x,y):return C(x,y)*factorial(y)
        def endpoints(r,b):return prod(fall(d,k)*factorial(c-k) for c,k,d in zip(dims,r,b))
        def event(r,s,u,b,q):
            if sum(u)!=1 or u[q]!=1:return 0
            return prod(fall(y,k-v)*fall(c-y-v,l-v)*factorial(c-k-l+v)
                        for c,k,l,v,y in zip(dims,r,s,u,b))
        def intersects(r):return tuple(x if y else 0 for x,y in zip(g,r))
        val=0
        if panels:
            u=(0,0,0,i)
            val=base[i]+pend(i,A)+pend(i,B)+(m-2)*pend(i,g)
            val+=pstep(i,A,B,u)+pstep(i,B,A,u)+(m-2)*(m-3)*pstep(i,g,h,t)
            for R in (A,B):
                val+=(m-2)*(pstep(i,R,g,intersects(R))+pstep(i,g,R,intersects(R)))
        for start,steps,w in paths[i]:
            b=list(start)
            score=-prod(map(factorial,dims))
            for q in steps:
                score+=(m-2)*(m-3)*event(g,h,t,b,q)
                for r in (A,B):
                    u=intersects(r)
                    score+=(m-2)*(event(r,g,u,b,q)+event(g,r,u,b,q))
                u=(0,0,0,i)
                score+=event(A,B,u,b,q)+event(B,A,u,b,q)
                b[q]+=1
            end=tuple(x-y for x,y in zip(dims,b))
            for r,mult in ((A,1),(B,1),(g,m-2)):
                score+=mult*(endpoints(r,start)+endpoints(r,end))
            val+=score*w
        return val
    @lru_cache(20000)
    def coeff(c,a):
        t=sizes(c)
        i=t[0]
        r=tuple(x-y for x,y in pairs(c,a))
        fixed,weights,P=terms(c)
        total=fixed+old.get(t,0)+sum(w*ways(a,b) for b,w in P)
        if panels or i in paths:
            total+=route_score(i,c[4:],tuple(x+y for x,y in zip(a,a[4:])),a[4:])
        for target,w in extra[t]:
            r0=target[0]
            if len(target)==1:
                total+=w*((m-3)*a[r0]-c[r0]*((n+2)//4-bin(r0).count('1')))
            else:
                r1=target[1]
                total+=w*((m-3)*a[r0]*(a[r1]-(r0==r1))-c[r0]*(c[r1]-(r0==r1)))
        for kind,b,w in probes[t]:
            if kind=='b' and a==b:total-=w*(m-3)
        if root or higher:
            x=quad(c[4:]);y=quad(tuple(u+v for u,v in pairs(a[:4],a[4:])));z=quad(a[4:])
            for l in range(-1,4):
                d=cells(n,i)[l]
                total+=root.get((i,l,x,x),0)*(1 if l<0 else x[l]*(d-x[l]))
                total+=(m-3)*root.get((i,l,x,y),0)*(1 if l<0 else d*z[l]-x[l]*y[l])
            for ds,Z,w in higher.get(i,[]):
                if not Z.get(x):continue
                def kernel(y,z):
                    return prod(moment(d,u,v,t,a) for a,d,u,v,t in zip(ds,cells(n,i),x,y,z) if a)
                total+=w*Z[x]**2*kernel(x,x)
                if Z.get(y):total+=w*(m-3)*Z[x]*Z[y]*kernel(y,z)
        return total+sum(w*both(r,c,b) for b,w in weights)
    vals=[];labelled=0;visited=set()
    for orbit in patterns(n):
        for u in set(orbit):
            assert u not in visited
            visited.add(u)
            assert len(u)==16 and min(u)>=0 and sum(u)==n
            for j in [1,2,4,8]:
                assert sum(x for k,x in enumerate(u) if k&j)==5
                for h in [1,2,4,8]:
                    if j!=h:assert sum(x for k,x in enumerate(u) if k&j and k&h)<5
            if ledger is not None:
                ledger[u]=coeff(tuple(a+b for a,b in pairs(u[:8],u[8:])),u[8:])
            labelled+=factorial(n)//prod(factorial(x) for x in u)
        vals.append(sum(coeff(tuple(a+b for a,b in pairs(u[:8],u[8:])),u[8:]) for u in orbit))
    assert labelled==prod(C(n,5)-i for i in range(4))
    print('labelled ordered quadruples accounted for:',labelled)
    assert len(vals)==966
    print(path,'quadruples',len(vals),'tests',dict(Counter(k[0] for k,w in proof)),flush=True)
    print('largest coefficient',max(vals))
    assert max(vals)<0
    print('Reduced boards excluded:' if any(extra.values()) else 'All boards excluded:',n,'points',m,'groups')
    return n,max(vals)
if __name__=='__main__':
    for f in sys.argv[1:]:verify(f)
