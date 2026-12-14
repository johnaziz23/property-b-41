#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -n "${LEAN_BIN:-}" ]; then export PATH="$LEAN_BIN:$PATH"; fi
lean --version
lake build
sh small/finish.sh
lake env lean Audit.lean
lake env lean AuditFinal.lean
for file in PropertyB41/*.lean; do
    mod=${file##*/}
    lake env leanchecker --verbose "PropertyB41.${mod%.lean}"
done
for file in PropertyB41/Replay/*.lean; do
    mod=${file##*/}
    lake env leanchecker --verbose "PropertyB41.Replay.${mod%.lean}"
done
echo 'All orders 21–28 checked with native_decide. See Finish41 for the final axiom report.'
