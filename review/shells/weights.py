"""Every column stands for one unordered triple, averaged over six names."""
from math import comb, prod, factorial
from itertools import product,permutations
from functools import lru_cache
from fractions import Fraction as F

def C(n,k): return comb(n,k) if 0<=k<=n else 0
def ways(c,b):return prod(C(x,y) for x,y in zip(c,b))
def cells(n,i):return (i,5-i,5-i,n-10+i)
def parts(i,j,k,h):return (h,j-h,k-h,5-j-k+h)
def types(n):
    return [t for t in product(range(5),repeat=4) if t[0]<=t[1]<=t[2] and ways(cells(n,t[0]),parts(*t))]
def orders(t):
    i,j,k,h=t
    return [(*q,h) for q in permutations((i,j,k))]
@lru_cache(None)
def sets(c,s):return [a for a in product(*(range(x+1) for x in c)) if sum(a)==s]
def hits(a):return int(a[0]+a[1] in (0,5))+int(a[0]+a[2] in (0,5))
@lru_cache(None)
def third(c,a,b):
    rem=tuple(x-y for x,y in zip(c,b))
    return ways(rem,a)+ways(rem,tuple(x-y for x,y in zip(a,b)))
@lru_cache(None)
def moment(n,i,j,t,d):
    def fall(a,k):return factorial(k)*C(a,k)
    return F(sum((-1)**(d-l)*C(d,l)*fall(t,l)*fall(n-i-j+t,l)*fall(i-t,d-l)*fall(j-t,d-l)
                 for l in range(d+1)),fall(n,2*d))
def valid(s,n,u,v):
    return [x for x in range(6) if u<=min(x,s-x) and v<=min(5-x,n-s-5+x)]
def squares(n,s):
    for u,v in product(range(min(s//2,5)+1),range(min((n-s)//2,5)+1)):
        I=valid(s,n,u,v)
        if I:yield u,v,I
@lru_cache(None)
def matrix(n,m,s,u,v,t):
    i,j,k,h=t
    I=valid(s or 5,n,u,v)
    B={}
    def add(x,y,w):
        B[x,y]=B.get((x,y),0)+w
    if s==0: # root E, layer |E intersect F|=i
        def M(a,b,l,d):
            return moment(5,a,b,l,u)*moment(n-5,5-a,5-b,d-l,v)
        if i in I:
            if j in I:add(i,j,M(i,j,h,k))
            add(i,i,M(i,i,i,5)/(m-2))
            if 5 in I:
                add(i,5,F(1,m-2));add(5,i,F(1,m-2))
        if 5 in I:add(5,5,F(1,(m-1)*(m-2)))
    else: # (number of hits - 1) times a square on an s-set
        c=cells(n,i);b=parts(*t)
        for a in sets(c,s):
            x,y=a[0]+a[1],a[0]+a[2]
            if x not in I:continue
            w=third(c,a,b)+F((hits(a)-1)*ways(c,a),m-2)
            if y in I:add(x,y,w*moment(s,x,y,a[0],u)*moment(n-s,5-x,5-y,i-a[0],v))
            add(x,x,w*moment(s,x,x,x,u)*moment(n-s,5-x,5-x,5-x,v)/(m-1))
    return B
def val(n,m,key,t):
    i,j,k,h=t
    tag,*p=key
    c=cells(n,i);b=parts(*t)
    if tag=='limit':return F(p[0],C(m,2))-C(i,3)
    if tag=='deg':
        l,=p
        q,r=divmod(m*C(5,l),C(n,l))
        return C(i,l)-F(C(n,l)*C(q,2)+q*r,C(m,2))
    if tag=='cover':
        s,l,*a=p
        if l!=i:return 0
        a=tuple(a)
        assert a in sets(c,s) and not hits(a)
        return (m-2)*third(c,a,b)-ways(c,a)
    if tag=='cap':
        l,*a=p
        if l!=i:return 0
        a=tuple(a)
        assert sum(a)==5 and ways(c,a)
        return ways(c,a)-int(a in ((i,5-i,0,0),(i,0,5-i,0)))-(m-2)*int(b==a)
    if tag=='sq':
        s,u,v,*z=p
        assert s==0 or 5<=s<=n//2
        assert u>=0 and v>=0
        I=valid(s or 5,n,u,v)
        assert len(I)==len(z)>0
        zz=dict(zip(I,z))
        return sum(w*zz[x]*zz[y] for (x,y),w in matrix(n,m,s,u,v,t).items())
    raise ValueError(key)

@lru_cache(None)
def invoice(n,m,s,t):
    c=cells(n,t[0]);b=parts(*t)
    P=[a for a in sets(c,s) if hits(a)==2]
    return sum(ways(c,a) for a in P), (m-2)*sum(third(c,a,b) for a in P)
def credit(n,m,s,ds,t):
    assert 5<=s<=n//2 and len(ds)==5 and min(ds)>=2
    a,b=invoice(n,m,s,t);d=ds[t[0]]
    slack=m*(C(n-5,s-5)+C(n-5,s))-C(n,s)
    return F(slack,C(m,2))-F((4*d-2)*a-2*b,d*(d+1))

@lru_cache(None)
def gram(n,m,d,t):
    c=[moment(n,5,5,i,d)/moment(n,5,5,5,d) for i in range(6)]
    i,j,k,h=t
    # sums are m times the averages over ordered triples
    T=1+(m-1)*c[i]
    S=(c[i]+F(1,m-1))*(1+c[i]+(m-2)*c[j])*(m-1)
    q=(m-1)*c[i]**2
    r=(m-1)*(m-2)*c[i]*c[j]*c[k]
    return T,S,1+q,1+3*q+r

def eigen(n,m,d,tag,b,c,t):
    T,S,tr2,tr3=gram(n,m,d,t)
    if tag=='small':return b*T-S
    if tag=='big':return S-b*T
    if tag=='square':return tr2-2*c+F(n-1 if d==1 else m,m)*c*c-(b-c)**2/m
    if tag=='cube':return tr3-2*c*tr2+c*c-b*(b-c)**2/m
    raise ValueError(tag)
