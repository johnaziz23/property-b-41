"""Cross-check the substitute certificate; never imported by Lean."""
from pathlib import Path
import shutil,sys,tempfile
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here=Path(__file__).resolve().parent
review=here.parent/'review'
sys.path.insert(0,str(review/'four'))
import replay
cert=here/'cert-24-40.json'
with tempfile.TemporaryDirectory() as tmp:
    # The archived bitset checker resolves its inputs relative to its script.
    scratch=Path(tmp)
    (scratch/'four').mkdir()
    shutil.copy2(cert,scratch/'four'/cert.name)
    shutil.copy2(review/'second.py',scratch)
    sys.path.insert(0,tmp)
    import second
    left,right={},{}
    assert replay.verify(cert,left)[1]==second.run(24,right)
    assert left==right and len(left)==14951
    print('Matched all',len(left),'ordered coefficients.')
