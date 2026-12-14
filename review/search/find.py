from lift import *
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import sys,time,json
def mask(c,j):return tuple(x if i>>j&1 else 0 for i,x in enumerate(c))
def valid(c,b):
    return all(0<sum(a for i,a in enumerate(b) if i>>j&1)<5 for j in range(3))
def rows(n,m,T,F):
    C=np.array([[binom(i,j) for j in range(n+1)] for i in range(n+1)])
    D=[{} for t in T]
    for j,g in enumerate(F):
        for i,a in g:D[i].setdefault(j,[]).append(a)
    for i,c in enumerate(T):
        cols=list(D[i])
        a=np.array([v for j in cols for v in D[i][j]])
        f=np.cumsum([0]+[len(D[i][j]) for j in cols])[:-1]
        if n>=22:
            for r,x in enumerate(c):
                if not x:continue
                yield ('point',i,r),cols,np.add.reduceat((m-3)*a[:,r]-x*((n+2)//4-r.bit_count()),f)
                for j in range(r,8):
                    if (r&j) or not c[j]:continue
                    yield ('both',i,r,j),cols,np.add.reduceat((m-3)*a[:,r]*(a[:,j]-int(j==r))-x*(c[j]-int(j==r)),f)
        b=np.array([v for s in range(n//2,4,-1) for v in options(c,s) if valid(c,v)])
        r=(c-a).T[:,None,:];B=b.T[:,:,None]
        N=(C[r,B].prod(axis=0)+C[r,(np.array(c).reshape(8,1,1)-B)].prod(axis=0))
        S=np.prod(C[c,b],axis=1)
        u=np.add.reduceat((m-3)*N-S[:,None],f,axis=1)
        for j,t in enumerate(b):
            yield ('c',i,*map(int,t)),cols,u[j]
        for v in set(map(tuple,a)):
            q=np.prod(C[c,v])
            if q<m-3:yield ('b',i,*map(int,v)),cols,np.add.reduceat(q-(m-3)*np.all(a==v,axis=1),f)
def build(n,m,T,F):
    keys=[];x=[];idx=[];ind=[0];scale=[]
    for key,cols,v in rows(n,m,T,F):
        if min(v)>=0:continue
        keys.append(key);x.extend(v);idx.extend(cols);ind.append(len(x));scale.append(max(abs(v)))
    K=sp.csr_matrix((np.array(x,dtype=float),idx,ind),shape=(len(keys),len(F)))
    return keys,K,np.array(scale)
