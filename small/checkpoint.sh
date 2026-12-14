#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
if [ -n "${LEAN_BIN:-}" ]; then export PATH="$LEAN_BIN:$PATH"; fi
lake build PropertyB41
lake env lean Audit.lean
for module in SmallData Inputs21 Inputs22 Inputs23 SmallLogic SmallBank SmallLedger FourCounts FreePay FreeWindow PruneWindow RepairCheck LastCases BatchPanels BundleCheck LastChecks ParallelEntries; do
    lake env leanchecker --verbose "PropertyB41.$module"
done
