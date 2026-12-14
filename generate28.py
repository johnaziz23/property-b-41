"""Encode the archived tests and both evaluators' common integer ledger in Lean.

The ledger checks are numerical only. Mathematically identifying its entries
with the uncompressed test scores remains a separate obligation.
"""
from collections import Counter
from pathlib import Path
from fractions import Fraction
import json, os, sys, itertools
root=Path(__file__).resolve().parent
os.chdir(root/'review')
sys.path.insert(0,str(root/'review'))
from four.replay import verify, patterns
from second import run
out=root/'PropertyB41'
assert __debug__
source=Path('four/cert-28-40.json')
n,m,entries=json.loads(source.read_text())
assert (n,m,len(entries))==(28,40,115)
def types():
    for i,j,k,h in itertools.product(range(5),repeat=4):
        if not (h<=i<=j<=k): continue
        cells=(13+i+j+k-h,5-i-j+h,5-i-k+h,i-h,5-j-k+h,j-h,k-h,h)
        if min(cells)>=0: yield ([i,j,k,h],cells)
tri=list(types())
assert len(tri)==44
def shapes(s,i,feat):
    d=(i,5-i,s-i,23-s+i)
    for v in itertools.product(*(range(min(5,x)+1) for x in d)):
        if sum(v)!=5 or v==(i,5-i,0,0):continue
        if s==5 and v==(i,0,5-i,0):continue
        if feat==4 or 0<v[feat]<d[feat]:yield v
def key(tag,*fields):
    p=list(fields)
    if tag in ('both','point','c'):
        j,*u=p
        t,d=tri[j]
        if tag=='c':
            assert len(u)==8 and all(0<=x<=y for x,y in zip(u,d))
            assert all(1<=sum(x for i,x in enumerate(u) if i&b)<=4 for b in (1,2,4))
            act=f'.colour {u}'
        elif tag=='both':
            a,b=u
            assert (a&b)==0
            act=f'.two {a} {b}'
        else:
            a,=u
            act=f'.degreeAt {a}'
        return f'.probe {t} ({act})'
    if tag=='pair':
        i=p[0]; flags=p[1:5];w=p[5:]
        assert all(x in (0,1) for x in flags) and sum(flags)<=1
        f=flags.index(1) if sum(flags) else 4
        assert len(w)==len(list(shapes(5,i,f)))
        return f'.pair {i} {f} {w}'
    if tag in ('guest','local'):
        s,i,*w=p
        assert s in ((1,2) if tag=='guest' else (14,))
        assert len(w)==len(list(shapes(s,i,4)))
        return f'.anchor {s} {i} {w}'
    assert tag=='old' and p[:3]==[14,0,0] and len(p)==9
    return f'.old {p[3:]}'
def publish(path,data):
    if '--check' in sys.argv:
        assert path.read_text()==data, path
    else:
        path.write_text(data)
names=Counter(k[0] for k,w in entries)
print(names,flush=True)
assert names==dict(both=63,point=14,c=6,pair=15,local=2,old=1,guest=14)
assert all(w>0 for _,w in entries)
data='''-- Generated from review/four/cert-28-40.json. See generate28.py.
import PropertyB41.Rules28
namespace PropertyB41.Case28

def rules : List (Nat × Rule) := [
''' + ',\n'.join(f'  ({w}, {key(*k)})' for k,w in entries)+'''
]

def tests28 : Tests := compile rules

theorem count28 : tests28.length = 115 := by
  rw [tests28,compile,List.length_map]
  decide +kernel

theorem sound28 : SoundAt 28 tests28 := compiled_sound rules

theorem from_negative (checked : NegativeAt 28 tests28) :
    ∀ H, Normal 28 H → Colourable H := exclude sound28 checked

end PropertyB41.Case28
'''
publish(out/'Data28.lean',data)
l1,l2={},{}
_,a=verify(str(source),l1)
b=run(28,l2)
assert a==b and l1==l2 and len(l1)==14951
print('Exact agreement on 14,951 patterns and maximum.',flush=True)
# Emit 24 scaled terms per class rather than a precomputed sign.
# Match the order of Scores.orbit, including repeated shapes.
def orbit_order():
    p=[(0,1,2,3)]
    for i in (1,2,3):
        p=[tuple(m[j] for j in old) for k in range(i,-1,-1)
           for m in [tuple([j for j in range(i+1) if j!=k]+[k]+list(range(i+1,4)))]
           for old in p]
    assert len(set(p))==24
    return p
def act(v,perm):
    return tuple(v[sum(((j>>i)&1)<<p for i,p in enumerate(perm))] for j in range(16))
rows=[]
for orb in patterns(28):
    v=orb[0]
    seq=[act(v,p) for p in orbit_order()]
    assert sorted(seq)==sorted(orb)
    scores=[Fraction(l1[q])*1482 for q in seq]
    assert all(x.denominator==1 for x in scores)
    rows.append((list(v),list(map(int,scores))))
assert len(rows)==966 and max(sum(x) for v,x in rows)==a*1482
print('Maximum after scaling by 1482:',int(a*1482))
header='''-- Data only. These are EXTERNAL ordered scores, NOT a verified evaluation
-- of the semantic tests. Lean checks all 24-term additions and signs.
import PropertyB41.Data28
namespace PropertyB41.Case28
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
abbrev Entry := Row × List Int
def good (v : Entry) : Bool :=
  v.1.length == 16 && v.2.length == 24 && decide (v.2.sum < 0)
'''
def chunk(ident,part):
    return f'def batch{ident} : List Entry := [\n'+',\n'.join(
        f'  ({v}, {x})' for v,x in part)+f'''\n]
theorem signs{ident} : batch{ident}.all good = true := by decide +kernel
'''
N=23
batches=[chunk(i,rows[j:j+N]) for i,j in enumerate(range(0,len(rows),N))]
footer='def ledger : List Entry := '+ ' ++ '.join(f'batch{i}' for i in range(len(batches)))
footer+='\ntheorem ledger_signs : ledger.all good = true := by\n  simp only [ledger,List.all_append,'+', '.join('signs'+str(i) for i in range(len(batches)))+', Bool.and_self]\n'
footer+='theorem ledger_size : ledger.length = 966 := by\n  simp only [ledger,List.length_append]\n  decide +kernel\nend PropertyB41.Case28\n'
publish(out/'Ledger28.lean',header+''.join(batches)+footer)
# The membership multiset is refined in increasing bit order; arrays
# encode the same relabellings that are used in computing the scores.
maps=[list(act(list(range(16)),p)) for p in orbit_order()]
rep={}
for i,(v,x) in enumerate(rows):
    for j,p in enumerate(maps):
        s=tuple(v[t] for t in p)
        rep[s]=6+24*i+j
assert len(rep)==14951
def route(s):
    if s in rep:return rep[s]
    for t,(i,j) in enumerate(itertools.combinations(range(4),2)):
        if all(not z or ((k>>i)&1)==((k>>j)&1) for k,z in enumerate(s)):return t
    raise AssertionError(s)
def grow(d):
    for q in itertools.product(*(range(min(5,x)+1) for x in d)):
        if sum(q)==5:yield tuple(x-y for x,y in zip(d,q))+q
roots=[(28,)]
for _ in range(3):roots=[x for d in roots for x in grow(d)]
assert len(roots)==150
codes=[[route(s) for s in grow(d)] for d in roots]
assert sum(map(len,codes))==15791
pre='''-- Generated witnesses. Every step is checked on its input shapes.
import PropertyB41.Route
namespace PropertyB41.Case28
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def batches := ['''+', '.join('batch'+str(i) for i in range(len(batches)))+''']
theorem flatten_batches : batches.flatten = ledger := by rfl
def renamings : List Row := ['''+',\n'.join(map(str,maps))+''']
'''
def mk(i):
    return f'''def codes{i} : Row := {codes[i]}
theorem check{i} : routed renamings batches (grow {list(roots[i])}) codes{i} = true := by decide +kernel
'''
publish(out/'Coverage28.lean',pre+''.join(mk(i) for i in range(len(roots)))+'end PropertyB41.Case28\n')
body='''-- Generated assembly of the individual shape checks.
import PropertyB41.Coverage28
namespace PropertyB41.Case28
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
def RoutedAll (D : List Row) := ∀ s ∈ D.flatMap grow, ∃ k, matchesRow renamings batches s k = true
theorem route_cons {d : Row} {D : List Row} {ns : Row}
    (check : routed renamings batches (grow d) ns = true)
    (next : RoutedAll D) : RoutedAll (d::D) := by
  intro s m
  rw [List.flatMap_cons] at m
  rcases List.mem_append.mp m with h|h
  · exact route_hit check h
  · exact next s h

theorem route_nil : RoutedAll [] := by simp [RoutedAll]
def prefixes : List Row := '''+str(list(map(list,roots)))+'''
theorem prefixes_ok : allShapes 3 = prefixes := by decide +kernel
theorem certified : RoutedAll (allShapes 3) := by
  rw [prefixes_ok]
  exact '''+''.join('(route_cons check%d '%i for i in range(150))+'route_nil'+')'*150+'''
end PropertyB41.Case28
'''
publish(out/'Assemble28.lean',body)
