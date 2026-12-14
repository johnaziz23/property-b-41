import os,sys
from pathlib import Path
root = Path.cwd()
os.chdir(Path(__file__).resolve().parents[1]/"review/search")
sys.path.insert(0,os.getcwd())
import full, vectors
import path as route
import panel
"""Turn discovery weights into integer multipliers; replay.py checks from scratch."""
from pair import *
from pathlib import Path
def export(n,m,mode=''):
    T,F=make(n)
    keys,K,scale=build(n,m,T,F)
    kd=dict(zip(keys,scale))
    Z=basis(n,m,T,F)
    matrices,items=library(n,m,T,F,Z)
    Ms=dict(matrices)
    routes={item[0]:item for item in items}
    cert=[]
    for key,c in json.loads((root/f'prov-{n}-{m}{mode}.json').read_text()):
        if key[0] in ('c','b','point','both'):s=kd[tuple(key)]
        elif key[0] in ('face','triple','apart'):s=1
        elif key[0]=='path':
            _,i,*b=key
            _,sizes,cols,allc,masks,M=routes[i]
            v=M[-1][b[0]]+M[-1][-1-b[-1]]-allc
            moves=[]
            for k,l in zip(b,b[1:]):
                q=next(d for d in range(4) if masks[k][d]!=masks[l][d])
                moves.append(q)
                v+=M[q][k]
            key=['path',i,*masks[b[0]],*moves]
            s=max(abs(v))*math.prod(math.factorial(d) for d in sizes)
        else:
            j={'pair':6,'higher':6,'old':4}.get(key[0],3)
            a=Ms[tuple(key[:j])]
            z=np.array(key[j:],dtype=float)
            s=abs(np.einsum('i,j,ijk->k',z,z,a)).max()
            if key[0]=='panel':
                s*=(m-1)*math.factorial(key[1])*math.factorial(n-key[1]-key[2])
        assert s>0
        cert.append([key,round(c*(10**68 if 22<=n<=25 else 10**45)/s)])
    with (root/f'cert-{n}-{m}{mode}.json').open('x') as f:
        json.dump([n,m,cert],f)
if __name__=='__main__':
    export(*map(int,sys.argv[1:3]),*sys.argv[3:])
