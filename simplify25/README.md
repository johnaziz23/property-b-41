# A second 25-point certificate

The archived paper certificate is unchanged. This alternative excludes a
40-row cover on 25 points **with every point pair covered**. It replaces
the separate path tests by a larger plan with only three signed repair
panels. It does not use a seven-incidence floor: 4d ≥ 24 gives only d ≥ 6.

## Reproduction

From the Lean project directory:

    python3 -B simplify25/compare.py
    python3 -B simplify25/generate.py --check

The first command compares the two archived integer evaluators, including
each ordered score, with no change to their source. The second checks the
translation into Lean. Neither command is required by the Lean build.

To rerun the optional floating-point search, use a new, empty scratch
directory. With NumPy and SciPy available, run these commands from the
Lean project directory (not needed to replay the saved inputs):

    src=$PWD/simplify25
    work=$(mktemp -d)
    (cd "$work" && python3 -B "$src/discover.py" && python3 -B "$src/export.py" 25 40)
    python3 -B review/four/replay.py "$work/cert-25-40.json"

The search fixes the available test types before solving. Numerical
optimisers may find different prices. Only a certificate that passes
integer verification is useful. The original discovery weights are in
prov-25-40.json, and the frozen integer version is cert-25-40.json.

## Where the numbers come from

There are 132 pair squares, 101 pair-coverage tests, 76 colouring tests,
17 two-point guest tests, five capacity tests and five local squares.
Their 336 terms use the existing evaluator. Three more tests weight the
same panel of orders. In each order 11 points are red, three distinct
points are free in a specified order, and the other 11 are blue.

For a row, the weight index is eight times its red count plus the
three-bit mask of the free points in that row, first slot least significant.
Unused codes carry zero. For rows A and B the signed multiplier of one
panel is z(A)² + 39 z(A)z(B). Nonnegativity applies to the total on
the board, not to that individual product.

To separate the two numerical checks the generator takes a finite
difference. Let R denote the 336 ordinary contributions and P the three
panels. Subtracting S(R+P) from SR+(S+1)P gives P exactly, with S=10¹².
The two certificates in this subtraction both pass the unmodified first
replay. After summing each orbit, multiply P by 38·39 to get the proposed
offset. The offsets are **not** assumed correct: one Lean calculation
checks that the ordinary sum plus each offset is negative, and a separate
one checks each offset from its panel weights.

The Lean panel calculation selects the three free points without
replacement. A permanent error forces all remaining points of a row to
one colour. For a pivot, all remaining points of its first row must be
red and those of its second blue. Contradictory requirements contribute
nothing. Group the unforced points by membership of A and B; there are
just four cells. Count the ways to pick the remaining reds by binomial
coefficients. Multiply by (11!)² for the permutations within the two
permanent colours. Equal point tags retain their multiplicities, as do
repeated orientations of a four-row pattern.
