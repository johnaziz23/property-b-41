"""Optional floating-point diagnostic on a trial histogram, never a proof."""
import os, sys
from pathlib import Path
here = Path(__file__).resolve().parent
os.chdir(here.parent / 'review/search')
sys.path.insert(0, os.getcwd())
import path as P
import numpy as np
T,F = P.make(24)
x = np.loadtxt(here/'trial.txt')
assert len(x)==len(F)==966 and abs(x.sum()-1)<1e-6 and x.min()>=-1e-6
for card in sorted(P.pieces(24,40,T,F),key=lambda c:c[0]):
    i,_,cols,allc,masks,_=card
    a,b=P.opt(card,x)
    print(i, round(allc@x[cols]/24,4), round(a,7), [masks[k] for k in b] if b else None)
