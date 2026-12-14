#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -u - <<'PY'
from four.replay import verify
from second import run
for n in range(21,29):
    first,second={},{}
    order, maximum = verify(f'four/cert-{n}-40.json',first)
    if order!=n or run(n,second)!=maximum or len(first)!=14951 or first!=second:
        raise ArithmeticError(f'Disagreement on {n} points')
print('All 119608 ordered scores and all eight maxima agree.')
PY
