#!/bin/sh
# Cache inventory, not a validity test. Run finish.sh to check freshness.
set -eu
cd "$(dirname "$0")/.."
lib=.lake/build/lib/lean/PropertyB41
for n in 21 22 23 24; do
  b=pending
  test ! -s "$lib/Base$n.olean" || b=built
  if [ "$n" = 21 ]; then
    r=pending
    test ! -s "$lib/Moves21.olean" || r=built
  else
    i=0; count=0
    while [ "$i" -lt 42 ]; do
      test ! -s "$lib/Replay/Q${n}B$i.olean" || count=$((count+1))
      i=$((i+1))
    done
    r="$count/42 batches built"
  fi
  printf '%s points: base %s, repairs %s\n' "$n" "$b" "$r"
done
if test -s "$lib/Finish41.olean"; then
  echo 'Finish41 present; confirm with lake build PropertyB41.Finish41'
else
  echo 'Finish41 not yet built'
fi
