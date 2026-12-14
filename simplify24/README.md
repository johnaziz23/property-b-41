# The reduced 24-point case: 414 tests

This certificate excludes 40 distinct five-sets on 24 points with every
pair covered and no proper two-colouring. It makes no assumption that the
five-sets meet. Two exact programs agree on all 14,951 ordered patterns.
The largest sum over the 24 permutations is strictly negative; see
[replay.txt](replay.txt) for the fraction. There are 966 orbits. The
3,263,306,781,970,875,024 count concerns ordered quadruples, not boards.

## What changed

The old certificate in review/four has 428 tests. The replacement uses
no v1 vector tests and no second differences in a single cell. It still
uses four free positions, unlike the 25-point replacement. In particular
this is not a 24-point application of the 25-point theorem.

Fix rows A and B. They divide the points into four cells. In a cell S
of size d, give row C one coordinate for each unordered pair x,y in S:
the difference of their membership indicators in C. Its dot product
with the vector for D is

    d |S ∩ C ∩ D| − |S ∩ C| |S ∩ D|.

Take all products of coordinates from different cells. The new dot
product is the product of the old dot products, by distributivity, not
independence. Multiply each vector by its signed occupancy weight. The
squared norm of their sum is nonnegative. This lets the search test
whether differences in two or three cells occur together, while Lean
reuses the single-cell proof. For a first difference the written
checker divides the dot product by d(d−1); the Lean input clears all
products of those denominators with the common factor 11,138,400.
The complete Lean score also has the older factor 1,482.

## Search diagnostic, not an impossibility proof

After 90 rounds the restricted three-slot search had not produced a
certificate. On its final fractional mixture [trial.txt](trial.txt),
condition on a pair of rows meeting in four points. In cell order
(neither, A only, B only, both), take (7,0,1,2) red, leave four more
points in the first cell free in order, and colour the rest blue.
The mean error-plus-pivot count was 0.8518029, short by 0.1481971.
This is a failed relaxation iterate, not an actual hypergraph.
[gap.txt](gap.txt) gives overlap, mass, minimum mean, and successive red
occupancies. The shortest-path calculation in gap.py tests the mixture
without enumerating permutations. It motivated retaining individual
conditional paths along with signed panels. It does not establish that
any particular feature is necessary.

## Lean checkpoint

| Block | Count | Status |
|---|---:|---|
| Probes, capacity, pair squares, two-point and balanced tests | 361 | Evaluation agreement; BaseBound checked |
| Products of cell differences | 38 | All 966 subtotals checked by native_decide |
| Degree-six probes and weighted one-point tests | 8 | Computed in the sign comparison |
| Four conditional paths and three signed panels | 7 | Evaluation agreement; RepairBound checked |

At 24 points the incidence floor is six (4d ≥ 23). Neither the seven used
at larger orders nor a fictitious extra point is used. For each conditional
path we draw the free points in order and choose the red subset. Counting
the permutations within each cell gives the product of the factorials
of its fixed red and blue counts. For a panel the factor is (10!)².

Order24.sound, agreement and close_ledger check the mathematical reduction
for all 414 tests using standard Lean axioms. Order24.conditional24 uses two
native_decide checks and has **two explicit premises**, BaseBound and
RepairBound. The table in Hints24 is not a theorem. Python supplies
proposed upper bounds, obtained by linearity from exact replays, and
Lean proves that those bounds would suffice. No sorry or new proof
axiom stands in for them. See [the declarations](../PropertyB41/Balance24.lean)
and [axioms](../order24-axioms.txt).

[Base24](../PropertyB41/Base24.lean) proves BaseBound.
[Moves24](../PropertyB41/Replay/Moves24.lean) joins the 42 batches, and
[LastChecks](../PropertyB41/LastChecks.lean) converts them to RepairBound.
Both premises are supplied in [Finish41](../PropertyB41/Finish41.lean).
See [the four-cell calculation](../small/README.md) and
[the complete axiom list](../final-axioms.txt).

## Reproduce from the Lean project root

    python3 -B simplify24/compare.py
    python3 -B simplify24/translate.py --check
    python3 -B simplify24/generate.py --check
    python3 -B simplify24/bounds.py --check
    lake build PropertyB41.Checkpoint24
    lake env lean Audit.lean  # after lake build of the root project

Use Python 3.9+ with assertions enabled. The archived evaluators are
unchanged. Lean builds without Python. For an optional floating-point
search, use Python 3.10+, NumPy and SciPy, with single-threaded BLAS.
From an empty scratch directory, set D to the absolute simplify24 path:

    python3 -B "$D/discover.py" 4 allmix path warm one point
    python3 -B "$D/export.py" 24 40

The warm start reuses permitted directions from the archived certificate,
not its verdict. Solver versions can change the search. The frozen
integer result is cert-24-40.json. For the optional three-slot diagnostic
run python3 -B simplify24/gap.py from the project root.
