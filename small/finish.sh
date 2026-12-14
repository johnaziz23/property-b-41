#!/bin/sh
# Run from any directory. Each of the 126 long panel chunks has a Lake cache key.
set -eu
cd "$(dirname "$0")/.."
if [ -n "${LEAN_BIN:-}" ]; then export PATH="$LEAN_BIN:$PATH"; fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
mkdir -p .lake/last
build() {
  if [ -e .lake/last/PAUSE ]; then
    echo "Paused between modules. Move .lake/last/PAUSE aside before resuming."
    exit 75
  fi
  name=$1
  printf '%s %s\n' "$(date -u +%FT%TZ)" "$name"
  lake build "PropertyB41.$name" >".lake/last/$name.log" 2>&1 ||
    { tail -35 ".lake/last/$name.log"; exit 1; }
}
case "${1:-all}" in
  all) build LastChecks
       for m in Base21 Moves21 Base22 Base23 Base24; do build "$m"; done
       for n in 23 22 24; do sh small/finish.sh "$n"; done
       build Finish41
       lake env leanchecker --verbose PropertyB41.Finish41
       tail -14 .lake/last/Finish41.log ;;
  22|23|24) n="$1"
       test -f "PropertyB41/Replay/Moves$n.lean" || python3 small/chunks.py "$n"
       j=0
       while [ "$j" -lt 42 ]; do build "Replay.Q${n}B$j"; j=$((j+1)); done
       build "Replay.Moves$n" ;;
  *) echo 'usage: sh small/finish.sh [22|23|24|all]' >&2; exit 2 ;;
esac
