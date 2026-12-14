from itertools import permutations,product,combinations
from functools import lru_cache
import math
def nbits(x):return bin(x).count("1")
def binom(n,k):return math.comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def options(c,s):
    if not c:return ((),) if not s else ()
    return tuple((a,)+r for a in range(max(0,s-sum(c[1:])),min(c[0],s)+1) for r in options(c[1:],s-a))
def columns(n):
    E=(1<<5)-1
    H=[]
    for i in range(5):
        F=((1<<i)-1)|(((1<<(5-i))-1)<<5)
        for j in range(i,5):
            for k in range(j,5):
                for h in range(i+1):
                    if not(0<=j-h<=5-i and 0<=k-h<=5-i and 0<=5-j-k+h<=n-10+i):continue
                    G=(1<<h)-1|((1<<(j-h))-1)<<i|((1<<(k-h))-1)<<5|((1<<(5-j-k+h))-1)<<(10-i)
                    H.append((E,F,G))
    return H
P=list(permutations(range(4)))
@lru_cache(None)
def rename(p,d=4):
    return tuple(sum((i>>v&1)<<j for j,v in enumerate(p)) for i in range(1<<d))
def expand(n):
    X=[];T=[];N=0
    for H in columns(n):
        c=[0]*8
        for v in range(n):
            c[sum((e>>v&1)<<i for i,e in enumerate(H))]+=1
        c=tuple(c); T.append(c)
        for a in options(c,5):
            if any(all(x==(y if i>>j&1 else 0) for i,(x,y) in enumerate(zip(a,c))) for j in range(3)):continue
            b=tuple(x-y for x,y in zip(c,a))+a
            X.append(b)
    return T,X
def make(n):
    T,X=expand(n)
    mp={tuple(t[v] for v in rename(p,3)):i for i,t in enumerate(T) for p in permutations(range(3))}
    D={}; F=[]
    for x in X:
        if x in D:continue
        F.append([])
        for p in P:
            y=tuple(x[v] for v in rename(p))
            D[y]=len(F)-1
            c=tuple(a+b for a,b in zip(y,y[8:]))
            if c==T[mp[c]]:F[-1].append((mp[c],y[8:]))
    return T,F
