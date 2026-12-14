"""Separate replay for the 40-row certificates. No project imports.
Uses concrete bitsets, recursively splitting the points' membership classes.
Scores scaled by 38*39. Python 3.9+.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
from math import factorial,comb,prod
from pathlib import Path
from fractions import Fraction
import json
if not __debug__: raise RuntimeError('Run without -O')
pop=getattr(int,'bit_count',lambda x:bin(x).count('1'))
def vec(s,bags):
    return tuple(pop(s&x) for x in bags)
def masks(groups,total,i=0):
    if i==len(groups):
        if total==0: yield 0
        return
    g=groups[i]
    s=0
    for k in range(min(total,pop(g))+1):
        for tail in masks(groups,total-k,i+1):yield s|tail
        s|=g&-g
        g&=g-1
def extend(n,rows=(),bags=None):
    if bags is None:bags=((1<<n)-1,)
    if len(rows)==4:
        yield rows,bags
    else:
        for r in masks(bags,5):
            if r in rows:continue
            sub=tuple(b&~r for b in bags)+tuple(b&r for b in bags)
            yield from extend(n,rows+(r,),sub)
def choose(a,b):
    return comb(a,b) if 0<=b<=a else 0
def colorcount(c,a,r):
    # count sets with r red in each class, first with all a red, then all blue
    red=blue=1
    for h,k,z in zip(c,a,r):
        red*=choose(h-k,z-k)
        blue*=choose(h-k,z)
        if not(red or blue):return 0
    return red+blue
def layer(bags):
    return sorted(vec(x,bags) for x in masks(bags,5))
def run(n, ledger=None):
    base=Path(__file__).parent
    N,m,prices=json.loads((base/'four'/f'cert-{n}-40.json').read_text())
    assert (N,m)==(n,40)
    # Triple indexing from actual three-row examples, without region formulas.
    def sig(A,B,C):return pop(A&B),pop(A&C),pop(B&C),pop(A&B&C)
    sample={}
    for rows,bags in extend(n):
        a,b,c=rows[:3];i,j,k,h=sig(a,b,c)
        if i<=j<=k:sample[i,j,k,h]=tuple(pop(s|t) for s,t in zip(bags,bags[8:]))
    keys=sorted(sample)
    assert len(keys)==44
    higher=defaultdict(list)
    tests=defaultdict(list);loc=defaultdict(list);pairs=defaultdict(list);old=[]
    guest=defaultdict(list);routes=defaultdict(list);constraints=[]
    full=(1<<n)-1;E=31
    for (kind,*arg),w in prices:
        assert type(w)==int and w>0 and all(type(v)==int for v in arg)
        if kind=='higher':
            i,*rest=arg;ds=rest[:4];z=rest[4:]
            assert 0<=i<=4 and len(ds)==4 and min(ds)>=0 and 2<=sum(ds)<=5
            f=31<<(5-i)
            bags=(E&f,E&~f,f&~E,full&~(E|f))
            good=[v for v in layer(bags) if v not in (vec(E,bags),vec(f,bags)) and all(d<=x<=pop(h)-d for d,x,h in zip(ds,v,bags))]
            assert len(z)==len(good)>0
            higher[i].append((ds,dict(zip(good,z)),w))
        elif kind=='pair':
            i,*rest=arg
            assert 0<=i<=4
            flags=rest[:4];z=rest[4:]
            assert set(flags)<={0,1} and sum(flags)<=1
            f=31<<(5-i)
            s=(E&f,E&~f,f&~E,full&~(E|f))
            t=flags.index(1) if sum(flags) else None
            good=[v for v in layer(s) if v not in (vec(E,s),vec(f,s)) and (t is None or 0<v[t]<pop(s[t]))]
            assert len(z)==len(good)
            pairs[i].append((t,dict(zip(good,z)),w))
        elif kind in ('local','v0','v1','v2','v3'):
            size,e,*z=arg;assert size==n//2 and 1<=e<=4
            r=(1<<(n//2))-1;r<<=5-e
            s=(E&r,E&~r,r&~E,full&~(E|r))
            good=[v for v in layer(s) if v!=vec(E,s)]
            assert len(z)==len(good)
            loc[e].append((dict(zip(good,z)),w,int(kind[1]) if len(kind)==2 else None))
        elif kind=='panel':
            start,width,*z=arg
            assert width in (3,4) and 2*start+width==n
            index=[(i,j) for i in range(6) for j in range(2**width) if 0<=5-i-pop(j)<=start]
            assert len(index)==len(z)
            constraints.append((start,width,dict(zip(index,z)),w))
        elif kind=='path':
            i,*args=arg
            b=args[:4];moves=args[4:]
            assert i in range(5) and len(b)==4 and min(b)>=0 and all(0<=v<4 for v in moves)
            dims=[n-10+i,5-i,5-i,i]
            steps=[]
            for q in moves:
                steps.append((tuple(b),q))
                b[q]+=1
            assert all(x<=y for x,y in zip(b,dims))
            routes[i].append((args[:4],b,steps,w))
        elif kind in ('guest','g0','g1','g2','g3'):
            size,e,*z=arg
            assert n>=22 and size in (1,2) and 0<=e<=size
            r=((1<<e)-1)|(((1<<(size-e))-1)<<5)
            s=(E&r,E&~r,r&~E,full&~(E|r))
            good=[v for v in layer(s) if v!=vec(E,s)]
            assert len(z)==len(good)
            guest[size,e].append((dict(zip(good,z)),w,int(kind[1]) if len(kind)==2 else None))
        elif kind=='old':
            assert arg[:3]==[n//2,0,0] and len(arg)==9
            old.append((arg[3:],w))
        else:
            idx,*v=arg;assert 0<=idx<44
            t=keys[idx];c=sample[t]
            if kind in ('b','c'):
                assert len(v)==8 and all(0<=x<=y for x,y in zip(v,c))
                if kind=='b':assert sum(v)==5
                else:assert all(0<sum(v[i] for i in range(8) if i&j)<5 for j in (1,2,4))
            elif kind=='both':assert 22<=n<=28 and len(v)==2 and min(v)>=0 and max(v)<8 and v[0]&v[1]==0
            else:assert 22<=n<=28 and kind=='point' and len(v)==1 and 0<=v[0]<8
            tests[t].append((kind,v,w))
    scale=38*39
    def weight(items,x,y,cells,b,c):
        out=0
        for z,w,l in items:
            dot=norm=1
            if l is not None:
                D=cells[l]
                norm=pop(D&b)*pop(D&~b)
                dot=pop(D&b&c)*pop(D&~(b|c))-pop(D&b&~c)*pop(D&c&~b)
            out+=w*z[x]*(norm*z[x]+38*dot*z[y])
        return out
    @lru_cache(None)
    def contrast(d,both,left,right,neither):
        # Draw unordered pairs sequentially. Nonzero products arise
        # only from both/neither (+) and left/right (-).
        if d==0:return 1
        v=0
        if both and neither:v+=both*neither*contrast(d-1,both-1,left,right,neither-1)
        if left and right:v-=left*right*contrast(d-1,both,left-1,right-1,neither)
        return Fraction(v,comb(both+left+right+neither,2)*2)
    @lru_cache(None)
    def color_terms(a,b,c,bags):
        # masks produces one concrete red set per allocation of the red labels.
        sizes=tuple(map(pop,bags));fixed=0;variable=[]
        for r in masks(bags,n//2):
            v=vec(r,bags)
            count=prod(comb(s,t) for s,t in zip(sizes,v))
            e=pop(a&r)
            def hit(g):return int(pop(g&r) in (0,5))
            for z,w in old:
                u=z[e];y=z[pop(b&r)]
                fixed+=count*w*(u*u+(m-1)*u*y)*((m-2)*hit(c)+hit(a)+hit(b)-1)
            if not loc[e]:continue
            cells=(a&r,a&~r,r&~a,full&~(a|r))
            x,y=vec(b,cells),vec(c,cells)
            g=weight(loc[e],x,y,cells,b,c)
            if g:
                fixed+=scale*g*count*(hit(b)+hit(c)-1)
                variable.append((v,scale*(m-3)*g))
        requirements=[]
        for (size,e),tests2 in guest.items():
            for r in masks(bags,size):
                if pop(a&r)!=e:continue
                cells=(a&r,a&~r,r&~a,full&~(a|r))
                x,y=vec(b,cells),vec(c,cells)
                price=weight(tests2,x,y,cells,b,c)
                if not price:continue
                occ=vec(r,bags)
                fixed+=scale*price*prod(comb(s,t) for s,t in zip(sizes,occ))*(sum((r&v)==r for v in (a,b,c))-(1 if size==2 else (n-2)//4+1))
                requirements.append((tuple(i for i,bits in enumerate(occ) for _ in range(bits)),price))
        return sizes,fixed,variable,requirements
    # Count labelled permutations by selecting the prefix set, then
    # drawing individual free points, without replacement. The factor
    # start!^2 orders the two ends. Keep signed weight per concrete
    # prefix set and, at each step, per concrete predecessor set and point.
    @lru_cache(None)
    def tables(i):
        D=(n-10+i,5-i,5-i,i)
        ends=defaultdict(int);trans=[defaultdict(int) for j in range(4)]
        base=0
        def subsets(b):return prod(comb(x,y) for x,y in zip(D,b))
        for start,width,z,w in constraints:
            def walk(b,k,count,ex,fx):
                if k==width:
                    price=count*z[er,ex]*(z[er,ex]+39*z[fr,fx])
                    post=tuple(x-y for x,y in zip(D,b))
                    ends[post]+=price
                    return price
                total=0
                for j in range(4):
                    left=D[j]-b[j]
                    if left:
                        d=list(b);d[j]+=1
                        v=walk(tuple(d),k+1,count*left,ex+((1<<k) if j&1 else 0),fx+((1<<k) if j&2 else 0))
                        trans[j][b]+=v
                        total+=v
                return total
            E0=31;F0=31<<(5-i)
            bags=(full&~(E0|F0),E0&~F0,F0&~E0,E0&F0)
            for prefix in masks(bags,start):
                er=pop(E0&prefix);fr=pop(F0&prefix)
                b=vec(prefix,bags)
                v=walk(b,0,w*subsets(b)*factorial(start)**2,0,0)
                ends[b]+=v
                base-=v
        for j,T in enumerate(trans+[ends]):
            for b in T:
                d=subsets(b)*(1 if j==4 else D[j]-b[j])
                assert T[b]%d==0
                T[b]//=d
        return base,ends,trans
    @lru_cache(None)
    def terminal(i,available):
        # The complement of a terminal block containing r must avoid r.
        D=(n-10+i,5-i,5-i,i)
        return sum(val*prod(choose(v,d-k) for v,d,k in zip(available,D,b)) for b,val in tables(i)[1].items())
    @lru_cache(None)
    def witness(i,j,available,must):
        return sum(val*prod(choose(a,k-u) for a,k,u in zip(available,b,must)) for b,val in tables(i)[2][j].items())
    def score(rows,bags):
        a,b,c,d=rows
        t=sig(a,b,c)
        p=tuple(x|y for x,y in zip(bags,bags[8:]))
        q,constant,traces,requirements=color_terms(a,b,c,p)
        v=vec(d,p)
        part=0
        if constraints:
            i=t[0];rooms=(full&~(a|b),a&~b,b&~a,a&b)
            part+=tables(i)[0]
            part+=sum(mult*terminal(i,vec(~r,rooms)) for r,mult in ((a,1),(b,1),(c,38)))
            for r,s,mult in ((a,b,1),(b,a,1),(a,c,38),(c,a,38),(b,c,38),(c,b,38),(c,d,38*37)):
                if pop(r&s)!=1:continue
                j=vec(r&s,rooms).index(1)
                part+=mult*witness(i,j,vec(~(r|s),rooms),vec(r&~s,rooms))
        if t[0] in routes:
            rooms=(full&~(a|b),a&~b,b&~a,a&b)
            D=tuple(map(pop,rooms))
            for first,last,steps,w in routes[t[0]]:
                subtotal=-prod(map(factorial,D))
                for r,weight in ((a,1),(b,1),(c,38)):
                    inside=vec(r,rooms)
                    for nums,red in ((first,True),(last,False)):
                        subtotal+=weight*prod(choose(h-k,x-k if red else x)*factorial(x)*factorial(h-x) for h,k,x in zip(D,inside,nums))
                for r,s,wgt in ((a,b,1),(a,c,38),(b,c,38),(c,d,38*37)):
                    common=r&s
                    if pop(common)!=1:continue
                    pivot_cell=next(j for j,mask in enumerate(rooms) if common&mask)
                    for before,j in steps:
                        if j!=pivot_cell:continue
                        for early in ((r,) if wgt==38*37 else (r,s)):
                            subtotal+=wgt*prod(choose(pop(mask&~(r|s)),x-pop(mask&early&~common))*factorial(x)*factorial(pop(mask&~common)-x) for mask,x in zip(rooms,before))
                part+=subtotal*w
        for indices,weight in requirements:
            count=v[indices[0]]
            if len(indices)==2:
                count=choose(count,2) if indices[0]==indices[1] else count*v[indices[1]]
            part+=37*weight*count
        for kind,r,w in tests[t]:
            if kind in ('b','c'):
                size=prod(comb(x,y) for x,y in zip(q,r))
                if kind=='c':part+=w*((m-3)*colorcount(q,v,r)-size)
                else:part+=w*(size-(m-3)*int(v==tuple(r)))
            elif kind=='point':
                i,=r
                part+=w*((m-3)*v[i]+q[i]*(pop(i)-((n-2)//4+1)))
            else:
                i,j=r
                # ordered pairs of different points
                part+=w*((m-3)*(v[i]*v[j]-(v[i] if i==j else 0))-(q[i]*q[j]-(q[i] if i==j else 0)))
        S=(a&b,a&~b,b&~a,full&~(a|b))
        x,y=vec(c,S),vec(d,S)
        for j,z,w in pairs[t[0]]:
            if x not in z:continue
            norm=dot=1
            if j is not None:
                # differences on unordered pairs of labels in the selected cell
                h=pop(S[j]&c&d)
                norm=x[j]*(pop(S[j])-x[j])
                dot=h*pop(S[j]&~(c|d))-pop(S[j]&c&~d)*pop(S[j]&d&~c)
            part+=w*z[x]*(z[x]*norm+(m-3)*z.get(y,0)*dot)
        for ds,Z,w in higher[t[0]]:
            if not Z.get(x):continue
            def dot(other):
                return prod(contrast(lev,pop(D&c&other),pop(D&c&~other),pop(D&other&~c),pop(D&~(c|other))) for D,lev in zip(S,ds))
            part+=w*Z[x]*(Z[x]*dot(c)+37*Z.get(y,0)*dot(d))
        return constant+scale*part+sum(w*colorcount(q,v,r) for r,w in traces)
    orbits=defaultdict(lambda:[0,0]);mass=0;nb=0
    for rows,bags in extend(n):
        # Intersection sizes of every subset of the four rows determine the 16 cells.
        a,b,c,d=rows
        def key(a,b,c,d):
            return (pop(a&b),pop(a&c),pop(a&d),pop(b&c),pop(b&d),pop(c&d),
                pop(a&b&c),pop(a&b&d),pop(a&c&d),pop(b&c&d),pop(a&b&c&d))
        h=min(key(*p) for p in permutations(rows))
        value=score(rows,bags)
        if ledger is not None:
            u=tuple(map(pop,bags))
            assert u not in ledger
            ledger[u]=Fraction(value,scale)
        orbits[h][0]+=value;orbits[h][1]+=1
        mass+=factorial(n)//prod(factorial(pop(b)) for b in bags);nb+=1
    assert mass==prod(comb(n,5)-i for i in range(4)) and len(orbits)==966
    assert all(24%v==0 for u,v in orbits.values())
    top=max(Fraction(u*(24//v),scale) for u,v in orbits.values())
    print(n,nb,'ordered patterns;',len(orbits),'orbits; maximum',top,flush=True)
    assert top<0 and nb==14951
    return top
if __name__=='__main__':
    import sys
    for arg in (sys.argv[1:] or range(21,29)):run(int(arg))
