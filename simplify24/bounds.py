"""UNPROVED upper bound hints: ordinary and repair orbit sums only."""
from pathlib import Path
import json,sys,tempfile
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'review'))
from four.replay import patterns,verify
path=here/'cert-24-40.json'
n,m,rows=json.loads(path.read_text())
def block(k):
    if k[0] in ('panel','path'):return 'repair'
    if k[0] in ('higher','point') or k[:2]==['guest',1]:return 'other'
    return 'base'
s=10**12
def scores(which):
    b={}
    with tempfile.TemporaryDirectory() as tmp:
        alt=Path(tmp)/'perturbed.json'
        alt.write_text(json.dumps([n,m,[(k,w*(s+(block(k)==which))) for k,w in rows]]))
        verify(alt,b)
    return b
a={}
verify(path,a)
b,c=scores('base'),scores('repair')
lines=[]
for orbit in patterns(n):
    u=list(orbit[0]);u[0]+=28-n
    def extract(x):
        v=sum(x[t]-s*a[t] for t in orbit)
        assert v.denominator==1
        return int(v)
    lines.append(f'({u}, {1482*extract(b)}, {extract(c)})')
assert len(lines)==966
data=('-- Untrusted hints. Each column needs its own separate proof.\n'
      'import PropertyB41.Engine\nnamespace PropertyB41.Order24\n'
      'set_option maxRecDepth 8192\nset_option maxHeartbeats 0\n')
labels=[]
for i in range(0,len(lines),24):
    labels.append(f'hints{i}')
    data+=f'def hints{i} : List (Row × Int × Int) := [\n  '+',\n  '.join(lines[i:i+24])+']\n'
data+='def hints : List (Row × Int × Int) := ['+', '.join(labels)+'].flatten\nend PropertyB41.Order24\n'
out=here.parent/'PropertyB41/Hints24.lean'
if '--check' in sys.argv: assert out.read_text()==data
else: out.write_text(data)
