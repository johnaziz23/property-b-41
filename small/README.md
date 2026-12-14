# 21–24 points: the last numerical checks

## What Lean has proved

[LastChecks.lean](../PropertyB41/LastChecks.lean) contains
`PropertyB41.SmallOrders.all_cases`. Its conclusion is the full lower bound.
That intermediate theorem has eight explicit hypotheses: a base and a repair
comparison at each order. [Finish41.lean](../PropertyB41/Finish41.lean)
uses the underlying assembly lemma with the proved checks. All 126 repair
batches and the separate order-21 repair passed. See [the final axiom
check](../final-axioms.txt) and [module replay](../final-replay.log).

| Points | Ordinary | Degree six | Tensor | Individual paths | Signed panels | Total |
|---|---:|---:|---:|---:|---:|---:|
| 21 | 515 | 0 | 0 | 12 | 0 | 527 |
| 22 | 386 | 3 | 0 | 11 | 3 | 403 |
| 23 | 398 | 6 | 0 | 8 | 4 | 416 |
| 24 | 361 | 8 | 38 | 4 | 3 | 414 |

Orders 21–23 use the archived certificates without changing a weight.
Order 24 uses the [simplified certificate](../simplify24/README.md).
The common reduction represents all ordered quadruples of distinct rows
by 966 representatives, including multiplicities for all 24 permutations.
Each coefficient is an integer after positive rescaling. In orders 21–23,
the base test adds a proposed repair allowance to the exact ordinary and
degree contributions and checks strict negativity. The other check proves
the actual repair contribution is no larger than that allowance. At 24,
the earlier tensor and degree checks are used with separate upper bounds
for the ordinary and repair contributions. No externally supplied bound
is used as an axiom.

At 21 the board may have a pair that occurs nowhere. The `free` predicate
in [SmallBank.lean](../PropertyB41/SmallBank.lean) and `N21.allowed` in
[LastCases.lean](../PropertyB41/LastCases.lean) forbid rules requiring pair
coverage and all point-degree probes at this order. At 22 and 23, coverage
of the other n−1 points implies 4d ≥ n−1, hence d ≥ 6.

## Reducing the repair cost

For two chosen rows A,B, knowing how many fixed red points belong to
each of A and B is insufficient for the path tests. The missing number
is how many belong to **both**. If the total red count is r, the two
row counts are a,b and the common count is c, the four cell counts in
(neither, A only, B only, both) order are

    r+c−a−b, a−c, b−c, c.

[FreeWindow.counts](../PropertyB41/FreeWindow.lean) proves this identity.
[FourCounts](../PropertyB41/FourCounts.lean) and [FreePay](../PropertyB41/FreePay.lean)
sum the red subsets by binomial multiplicities after removing forced
points. The code still visits ordered free slots, grouping duplicate tags.
It does not enumerate each red subset, and it does not reduce every
four-slot calculation to 256 evaluations.

[PruneWindow](../PropertyB41/PruneWindow.lean) rejects a partial sequence
if the cells already visited are not a prefix of the required path.
[BatchPanels](../PropertyB41/BatchPanels.lean) adds the signed weights
before running the slot walk. A checked change of ordering handles the
interleaved path and panel tests at 22. The three or four panels of one
order now share one walk. The pruned and batched calculations are proved
equal to the original sums, including multiplicities, before numerical
checking. The arithmetic uses Lean integers, not floating point.

## Replay and resume

From the Lean project directory, with the named Lean 4.36.0 toolchain:

    sh small/status.sh
    sh small/checkpoint.sh
    sh small/finish.sh
    sh replay-lean.sh

The first command only inventories cached modules. The second checks the
conditional development; the third builds the full proof. The fourth
also replays the declarations with leanchecker. Use LEAN_BIN for the
toolchain bin directory. A clean replay can take many hours. Only run one
full replay at a time. Cached .olean files can save work; Lake checks
whether their inputs are current. The logs under .lake/last are local,
not proof artifacts. To pause finish.sh between modules, create
.lake/last/PAUSE. Move that file aside and rerun finish.sh to resume.

Orders 22, 23 and 24 each have 42 repair batches of 23 representatives.
Use `sh small/finish.sh 23`, for example, to run just that repair block.
[The generator](chunks.py) writes no arithmetic result: each generated
module evaluates a specified ledger batch with native_decide. The
aggregation proofs use the ledger's actual concatenation of the 42 lists.
Lean's compiler and runtime belong to the trust base for native_decide.
Replaying a compiled module with leanchecker does not rerun native_decide.

### Checks at the checkpoint

- [Conditional build, axioms and module rechecks](checkpoint.log).
- [Smoke test](Smoke.lean) on ledger indices 357 and 395 (zero-based):
  [base and unbatched repair results](smoke.log). This is not an exhaustive check.
- [First compiled 23-point batch](first-chunk.log) and [recheck](first-recheck.log).
- [Independent arithmetic outside Lean](reference.log): both archived programs
  agreed on all 44,853 ordered scores. Rerun with `sh small/check-three.sh`.
  For a fresh translation comparison run `python3 -B small/generate.py --check`.
  Neither program is called by a Lean theorem.
