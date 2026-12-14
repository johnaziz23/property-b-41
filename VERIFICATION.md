# Five-uniform Property B: m(5) ≥ 41

14 December 2026 · John Aziz

Every collection of at most 40 five-element sets admits a red–blue colouring
that splits every set. There is no intersection restriction or bound on the
ambient number of points. [Core.lean](PropertyB41/Core.lean) defines the
statement. [Finish41.lean](PropertyB41/Finish41.lean) proves it as
`PropertyB41.lower_bound_41 : PropertyB41.LowerBound41` with no certificate
hypotheses. This is a lower bound, not a determination of m(5).

**Verification.** Lean 4.36.0 built the theorem. The [axiom report](final-axioms.txt)
lists `propext`, `Classical.choice`, `Quot.sound` and exactly 138 compiler-generated
`native_decide` dependencies. There is no `sorryAx` or user-supplied axiom.
This is compiler-assisted verification, not kernel-only verification.
[AuditFinal.lean](AuditFinal.lean) checks the exact list in both directions
and applies the result to an arbitrary board. The [replay log](final-replay.log)
includes the 223 distinct proof modules rechecked with leanchecker. It is
a cached replay: the native calculations ran during the original incremental
build, not a second time in leanchecker. The archive omits all compiled modules.

Read the [written argument](review/proof.md) and the [small-order checks](small/README.md).
The Lean proof uses alternative certificates at 24 and 25 points.

Shuai Li’s group at Shanghai Innovation Institute, China, [reported m(5) ≥ 35
on 13 November 2026, Table 2](https://www.sii.edu.cn/2026/1113/c54a1358/page.htm).
The introduction credits their use of compatibility constraints across local
configurations. Their announcement makes a separate Lean claim for k ≥ 12.

## Replay

1. With Python 3.9+ and assertions on, run
   `sh review/check.sh > actual.txt && cmp review/replay.txt actual.txt`.
   The two standard-library programs independently compute the scores
   from the same eight certificates. The stored output from this run
   (fresh.txt) matches the original replay byte for byte. The 119,608
   comparisons concern ordered four-row patterns across eight sizes, not
   119,608 hypergraphs. All eight maxima are strictly negative.
2. With Lean 4.36.0, run `sh small/checkpoint.sh` for the conditional
   development or `sh replay-lean.sh` for the full verification (many hours).
   Set LEAN_BIN to the
   toolchain bin directory if needed. No Mathlib dependency. The script
   builds, prints theorem signatures and axioms, then rechecks each
   declaration-bearing module with leanchecker. See final-axioms.txt and final-replay.log. The numerical check runs in parallel; set
   LEAN_NUM_THREADS to limit concurrency. No Python, prior build
   products or external libraries are needed for this step. Start from
   an unpacked archive to force a fresh numerical check. Replaying an
   existing olean with leanchecker does not rerun native_decide.
3. `shasum -a 256 -c SHA256SUMS` checks the saved inputs and sources.
   The written argument is in review/proof.md; the original certificate data
   and arithmetic checkers are unchanged.

## What Lean proves

* Normalisation (theorem `PropertyB41.normal_iff` in Normal.lean):
  the unrestricted statement is equivalent to eight finite cases, each
  with 40 distinct canonical rows. At 21 points pair coverage is not
  required. At 22–28 it is. This includes lifting, merging, padding,
  and the exclusion of 29 or more points after reduction.
* Scores and Assembly: nonnegative integer weights preserve nonnegative
  total score. Summing over 24 orderings multiplies that total by 24.
  With the two stated obligations for each size, a negative orbit score
  contradicts the existence of a cover.
* Repair: the endpoint-error or single-pivot lemma for every order.
* Weights, Panel and Distinct: the signed square identity, the conditional
  count with factors 38 and 37, and nonnegativity for each full-order panel
  with arbitrary signed weights, accounting for distinct rows.

## Order 28: proof and trust boundary

Optional provenance check: run `python3 -B generate28.py --check` to reproduce the Lean inputs
from the original JSON. The generator requires the two arithmetic
checkers to agree on each of 14,951 ordered scores. It emits the
115 rule descriptions, a 966-entry numerical ledger and the
shape-to-ledger index. The `--check` mode compares these with the saved
Lean sources rather than replacing them. See check28.log. The Python
programs are **not** part of the Lean kernel.

* [Data28](PropertyB41/Data28.lean): `count28` and `sound28` establish
  exactly 115 entries and SoundAt 28 for their direct meanings. Their
  coefficients use a common factor 38 × 39 = 1,482 to clear denominators.
  The 115 include 63 both, 14 point, 6 colour, 15 pair, 14 guest, 2 local
  and 1 old. Surplus, Observation and Rules28 prove validity by summing
  over actual points, pairs and colourings. No enumeration of the
  2^28 subsets is needed for soundness.
* [Shapes28](PropertyB41/Shapes28.lean), Route, Coverage28 and Assemble28
  prove coverage by splitting every membership cell as each row arrives.
  The generated witnesses either certify a repeated row or supply an
  exact match after a cell reindexing. The theorem `represented` guarantees
  a match for any four distinct legal rows. Repeated rows have score zero.
* [Ledger28](PropertyB41/Ledger28.lean): `ledger_size` and `ledger_signs`
  check 966 records, each with 16 cell sizes and 24 signed integers
  whose sum is strictly negative. These are external numbers. The signs
  do not establish that the numbers implement the rules.
* [Short28](PropertyB41/Short28.lean), Cells28 and Kernel28: `how_many`
  and `fast_eq` verify a shorter evaluation of 92 rules (point, both,
  pair), including subtraction of the diagonal and the vector inner
  product.
* [Select28](PropertyB41/Select28.lean), Binomial28 and Projection28
  prove the remaining 23 formulas: 6 colour, 14 guest, 2 local and
  1 old. Partition the 28 points by the four membership bits. For
  cell sizes nᵢ and selected counts kᵢ, all selections with those
  counts have the same contribution. Its multiplicity is the product
  of binomial(nᵢ,kᵢ) over cells. `grouped_eq` proves this exactly by
  Pascal's recurrence. `fastBin_eq` verifies the cached implementation.
  The tests on pairs count unordered pairs once. The colour probes
  select only the required size because the eight counts sum to it.
* [Semantics28](PropertyB41/Semantics28.lean) proves the executable
  evaluator equals the weighted meaning for every allowed rule and
  every distinct legal quadruple represented by its cell counts.
  Frame28 and Rotation28 supply the representation and prove that
  every permitted relabelling preserves the sum over all 24 orders.
  [Agreement28](PropertyB41/Agreement28.lean) proves `agree_of_check`
  from one Boolean equality. Its proof uses no compiler axiom.
* [Native28](PropertyB41/Native28.lean) establishes that equality.
  Lean evaluates all 966 representatives, summing 24 evaluations of
  115 rules for each. It compares **sums**, which is precisely the
  obligation in `EvaluationAgreement`; it does not assert the external
  column order is correct. The scheduling lemma equates 42 parallel
  batches with the single check on the flattened ledger.
  This is the order-28 use of `native_decide`. The numerical equality
  relies on Lean's compiler and runtime via a generated axiom; this
  is not a kernel-only proof. The ledger, generator and Python
  arithmetic are not trusted. The source contains no sorry or
  user-declared axiom.
* [Finish28](PropertyB41/Finish28.lean) applies the proved agreement to
  `close28`. `colourable28` has no residual evaluation hypothesis:
  any 40 distinct canonical five-sets on 28 points covering every
  point pair can be split by one red–blue colouring.

As a negative control, `lake env lean --run Perturb28.lean` increases
one signed entry of the first record by one in memory. Its sum remains
negative, so the old sign check succeeds. The recomputed sum disagrees,
and the new check rejects the perturbed record. No data file is modified.

## One verifier for orders 26, 27 and 28

| Order | Weighted tests | Occupancy limits included | Colouring sample size |
|---|---:|---:|---:|
| 26 | 246 | 1 | 13 |
| 27 | 224 | 1 | 13 |
| 28 | 115 | 0 | 14 |

The last column concerns local tests (and old tests where used).
The [engine](PropertyB41/Engine.lean) takes the order and the plan as
arguments. To check the origin of the two new lists of weights, run
`python3 generate_plans.py --check`. They are inputs to Lean, not
trusted statements about the output. No new ledger is needed.

* **Reuse the 966 representatives.** Four legal rows on n points are
  still four legal rows on 28 labels. Every extra label has membership
  pattern 0000, fixed by all 24 permutations of the four rows.
  [Live](PropertyB41/Live.lean) proves that cancelling exactly 28−n
  copies of this tag gives the correct multiset. It does not assume
  that the extra labels satisfy any degree or coverage requirement.
  Subset counts and incidence tests use only the n active points.
* **Charge each slot once.** [Capacity](PropertyB41/Capacity.lean)
  takes the canonical five-subsets with the prescribed eight counts.
  The matching rows inject into that list, since the board has no
  repeated rows. With three named rows the score subtracts their own
  uses as well as 37 times the fourth row's use. Summing over the 37
  remaining choices is therefore 37 times the unused capacity.
* **Semantic proof.** [Choices](PropertyB41/Choices.lean) handles
  the variable sample size. [Probes](PropertyB41/Probes.lean) restricts
  point and pair tests to active labels. For n = 26, 27, 28, pair
  coverage gives degree at least seven because 4d ≥ n−1.
  [Meaning](PropertyB41/Meaning.lean) proves the formula identities
  and nonnegative total on any alleged cover.
  [ReduceOrders](PropertyB41/ReduceOrders.lean) connects these proofs
  to a single finite sign check. Its theorem `Engine.close` uses
  only the usual logical axioms.
* **Computation.** [Numbers](PropertyB41/Numbers.lean) uses two
  `native_decide` calls for strict negativity, one per new order.
  These do not assert equality with the Python scores.
  [Regression](PropertyB41/Regression.lean) instead proves the new
  evaluator at 28 identical to the old one for every input run list,
  then reuses the original checked numerical equality. This avoids
  running the same expensive numerical calculation twice. The reduction to orders
  21–25 uses three compiler-assisted checks.

## Order 25: separating the two calculations

At 25 points the incidence floor drops to six. [Safe25](PropertyB41/Safe25.lean)
checks the ordinary tests without using the seven-incidence argument.
Lean uses an [alternative certificate](simplify25/README.md); the one in
review/four is unchanged. The replacement has 336 ordinary tests and three
signed panels, with no separate path tests. Both archived Python checkers
agreed on all 14,951 ordered scores of this replacement. To reproduce that
cross-check use `python3 -B simplify25/compare.py`.

[Draw25](PropertyB41/Draw25.lean) and [Events25](PropertyB41/Events25.lean)
interpret three ordered free slots, eleven permanent reds and eleven
permanent blues. [Window25](PropertyB41/Window25.lean) proves that the
signed panel contribution is sound and can be calculated from tags.
[Forced25](PropertyB41/Forced25.lean) removes compulsory and forbidden
points from a selection. [Cells25](PropertyB41/Cells25.lean) groups the
remaining points into four cells. [Payments25](PropertyB41/Payments25.lean)
proves that each error and pivot has precisely the stated cost.
[Fast25](PropertyB41/Fast25.lean) proves the accelerated calculation equal
to the original sum, including repeated tags.

For each of the 966 representatives the two checks use the same proposed
integer offset. [Base25](PropertyB41/Base25.lean) checks that adding it to
the ordinary score gives a strictly negative sum. [PanelNumbers25](PropertyB41/PanelNumbers25.lean)
checks that the independently evaluated signed panels give exactly that
offset. [Finish25](PropertyB41/Finish25.lean) combines the results. No
Python calculation or unproved agreement hypothesis is needed. Both
numerical checks use `native_decide`, so this is not kernel-only.
Their build logs are Base25.log and PanelNumbers25.log. The later whole
project replay used those compiled modules.

## Closing orders 21–24

[LastCases.lean](PropertyB41/LastCases.lean) combines the four base and four
repair proofs with the cases above. At 21 the tests do not assume pair coverage.
At 24 the [simpler certificate](simplify24/README.md) avoids v1 tests and repeated
difference axes. Its 414 tests include the tensor and sign comparisons.

The native checks are: five at orders 25–28, two tensor/sign checks at 24,
four base checks for 21–24, one repair check at 21, and 3 × 42 repair batches
for 22–24. Each batch checks 23 representatives. The assembly uses Boolean
conjunction to join the actual batch conclusions, not a count of successful runs.

A plain `lake build` targets the intermediate conditional result. For the final
one, use `sh replay-lean.sh`. To inspect an already built proof run:

    lake build PropertyB41.Finish41
    lake env lean AuditFinal.lean
    lake env leanchecker --verbose PropertyB41.Finish41
