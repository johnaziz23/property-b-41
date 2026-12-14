# A lower bound of 41 for Property B at uniformity five

John Aziz · 14 December 2026

This computer-assisted proof does not assume any earlier lower bound. The [Lean formalisation](../PropertyB41/Finish41.lean) proves the same statement using alternative numerical certificates for 24 and 25 points. See [verification details](../VERIFICATION.md) for the compiler-assisted calculations and [authorship and review](../README.md#authorship-and-review) for AI use.

**Theorem.** Every family of at most 40 five-element sets admits a red–blue colouring with no monochromatic set. Equivalently, m(5) ≥ 41.

Call the sets rows. A cover has a monochromatic row in every colouring. Rows need not intersect.

### Prior work

Grill and Linzmayer gave [the lower bound 32](https://arxiv.org/abs/2403.05674) for m(5). On 13 November 2026, Shuai Li (李帅) and colleagues at the Shanghai Innovation Institute, China, [reported m(5) ≥ 35 in Table 2 of their research announcement](https://www.sii.edu.cn/2026/1113/c54a1358/page.htm). In colouring terms, their result covers all families with at most 34 edges. Their account emphasises a constraint important here too: the worst local configurations may demand incompatible degrees or incidences in the same hypergraph. The announcement describes end-to-end Lean verification for a separate theorem for k ≥ 12.

The bound here extends the guarantee to 40 edges. We work with weighted inequalities on four distinct edges and check the resulting inequalities by exact arithmetic. We do not use the bound of 35 as a premise.

## 1. Reduction to eight finite exclusions

Suppose there is a cover with at most 40 rows. Keep identifying two points in no common row, removing duplicate rows if necessary. Every colouring of the smaller set of points lifts to one of the original points with identical row colours, and row size stays five. Thus we retain a cover. This terminates in a reduced family: every point pair belongs to a row.

On n points every degree in a reduced family is at least L = ceiling((n−1)/4): a row containing a particular point accounts for at most four of its neighbours. At n≥29 we would need at least 29×7=203 incidences, more than 40×5=200. At 28 the minimum is 196, so we keep this case.

If at most 21 points remain, add unused labels up to 21. At each order now under consideration, pad to m=40 rows, adding five-sets one at a time that are not already in the family. There are more than 40 five-sets available. The resulting rows are distinct. Coverage persists, and at orders 22 through 28 every pair still occurs. It suffices to exclude these eight cases:

| Points | Extra hypothesis | File in four/ | Weighted tests |
|---:|---|---|---:|
|21|none|cert-21-40.json|527|
|22|every pair occurs|cert-22-40.json|403|
|23|every pair occurs|cert-23-40.json|416|
|24|every pair occurs|cert-24-40.json|428|
|25|every pair occurs|cert-25-40.json|324|
|26|every pair occurs|cert-26-40.json|246|
|27|every pair occurs|cert-27-40.json|224|
|28|every pair occurs|cert-28-40.json|115|

## 2. Proof by weighted inequalities

Suppose one of these families exists. Sample four distinct rows E,F,G,H uniformly in order. Each test below assigns a rational score to the ordered quadruple. Under the stated hypotheses each score has nonnegative expectation. Its value on an individual quadruple can be negative.

Each certificate contains n,m and a list of test keys with positive integer multipliers. Add the weighted scores and sum over all 24 permutations of the four rows, including repetitions of the same pattern. We check that this sum is **strictly negative for every possible quadruple type**. Then its expectation is negative. But taking all 24 orders multiplies the original expectation by 24, a contradiction. The numerical search is not used to justify any inequality.

Write I_J(S) for the indicator that row J is wholly in S or wholly outside S. For any red set S, let R(S) count such rows. The assumption is R(S)≥1 for every S. Set s=floor(n/2).

**Reading the certificates.** Each JSON array is [n,m,entries]. Each entry is [key,positive multiplier]; the key begins with its tag. The multipliers are positive, but the feature weights z inside keys can have either sign. All indices start at zero. List integer tuples in ascending lexicographic order (first coordinate most significant), after exclusions. For a vector of cell sizes D, an occupancy means a tuple with sum five and coordinate j in 0 through D_j inclusive. The fourth row is always distinct from the first three.

## 3. Tests that fix three rows

Index the eight cells of E,F,G by 0,...,7, setting bits 1,2,4 for membership in E,F,G respectively. Let c be their sizes and a the numbers of points H takes from them. A triple key is

    (|E∩F|, |E∩G|, |F∩G|, |E∩F∩G|).

Use the zero-based lexicographic list of feasible keys with the first three entries nondecreasing. In detail, take (i,j,k,h) with 0≤i≤j≤k≤4, 0≤h≤i and all coordinates of

    c=(n−15+i+j+k−h, 5−i−j+h, 5−i−k+h, i−h, 5−j−k+h, j−h, k−h, h)

nonnegative. There are 44. The key after the tag gives this triple index followed by eight counts for **c** or **b**, a cell index for **point**, or two cell indices for **both**. The selected test contributes zero unless the ordered triple has exactly the indicated key; do not sort it again. Write W(c,b)=product of C(c_i,b_i), invalid binomials zero. If the red set takes counts b from these cells, the number of such colourings hit by H is

    N(c,a,b) = W(c−a,b) + W(c−a,c−b).

For blue H the red points avoid H; for red H the blue points avoid H. There are m−3=37 choices of H. All four tests in this section have nonnegative mean even conditionally on the first three rows.

* **c**, specified b splitting E,F,G: use 37 N(c,a,b) − W(c,b). The sum of hits by the remaining rows covers the whole class.
* **b**, specified occupancy b of size five: use W(c,b) − 37 [a=b]. There are at most W distinct such rows.
* **point**, specified cell i: use 37 a_i − c_i (L−popcount(i)). Each point has at least L appearances, of which exactly popcount(i) have been used.
* **both**, indices i,j with bitwise AND zero: put δ=[i=j]. Use

      37 a_i (a_j−δ) − c_i (c_j−δ).

  There are c_i(c_j−δ) ordered pairs of distinct points in the indicated cells. None occurs together in E,F,G, so each must occur together in some remaining row. The correction also handles i=j=0. It counts the two orientations consistently. This and **point** are used only at 22 through 28.

## 4. Square tests

**pair.** Fix E,F with the specified intersection size; otherwise use zero. Form the four cells in order E∩F, E only, F only, neither. Each remaining row J gets a weight z_J determined by its four occupancy counts. The test selects either a scalar feature v_J=1, or one of those cells D of size d. In the latter case v_J is the vector of indicator differences 1[u in J]−1[v in J] over unordered point pairs u<v in D (fix a common label order). Thus, writing x=|G∩D|, y=|H∩D|, t=|G∩H∩D|,

    <v_G,v_H> = dt−xy,       ||v_G||² = x(d−x).

The score is

    z_G² ||v_G||² + 37 z_G z_H <v_G,v_H>.

Summing over ordered G,H distinct among the 38 remaining rows gives 37 times the squared norm of the sum of z_J v_J. The key gives the intersection size, four flags (zero or one flag set), then weights in lexicographic order of possible occupancy quadruples summing to five. Omit the occupancies of E,F and, for a selected cell, occupancies taking none or all of that cell, whose feature is zero.

**higher (n=24).** Keep the same cells and score as **pair**, but use products of differences. The key after the tag gives i=|E∩F|, four nonnegative orders r_j, then z. For a cell of size d with order r, choose 2r distinct points uniformly in order, and make consecutive pairs. For row J take the product of its membership differences along the pairs. Multiply across independently sampled cells. For each choice of points the sum-of-squares argument for **pair** applies. Average it over the choices. Omit the E,F occupancies and any occupancy x with min(x_j,D_j−x_j)<r_j somewhere, since the product then vanishes.

In a cell put x=|G∩cell|, y=|H∩cell|, t=|G∩H∩cell|. Define the normalised kernel for G,H by

    K_r = sum over a=0,…,r of
          (−1)^(r−a) C(r,a) (t)_a (d−x−y+t)_a (x−t)_(r−a) (y−t)_(r−a)
          divided by (d)_(2r).

Here (u)_v is the falling factorial, zero for u<v. A nonzero contribution pairs a common point with an exterior point (positive) or pairs a G-only point with an H-only point (negative). Each has two orientations. Thus the actual expectation is **2^r times K_r**. The certificate uses K_r, dropping that common positive factor in both diagonal and cross terms. Equivalently scale each difference by 1/√2. Use the product of K_r over cells for the dot product and put H=G for the norm. K_0=1. The second evaluator draws one pair at a time with this same normalisation.

**local.** Sum over all red sets S of size s with |E∩S|=e, where 1≤e≤4 is prescribed. Weight each remaining row J by z_J indexed by occupancy in E∩S, E only, S only, neither. The key lists s,e and the vector in lexicographic order, excluding the occupancy of E. For each S the score is

    (z_F² + 38 z_F z_G) (37 I_H(S) + I_F(S) + I_G(S) − 1).

Average first over H. The second factor becomes R(S)−1 because E is mixed. With E and S fixed, summing the first factor over ordered distinct F,G gives 38 times (sum over J other than E of z_J)². The product is nonnegative after summation.

**v1 (n=24).** Use the same key layout and weight list as **local**. Replace the first factor by

    z_F² ||v_F||² + 38 z_F z_G <v_F,v_G>,

using the **pair** vector in cell 1 of the E,S partition, i.e. E outside S. No extra occupancies are removed from the weight list. Even when this vector is zero the weight still has a slot. The identical conditional averaging now yields a squared norm instead of a scalar square.

**old.** The key is s,0,0 followed by six weights indexed by 0,...,5. Sum over all red sets S of size s, writing z_J for the weight at |J∩S|. The score ignores H and is

    (z_E z_F + z_E²/39) (I_G(S) + (I_E(S)+I_F(S)−1)/38).

Averaging over G turns the second factor into (R(S)−1)/38. Summing the first over ordered distinct E,F gives (sum z_J)². Again the expectation is nonnegative.

**guest (reduced cases only).** Fix E. Instead of a red set, use a set T of size t=1 or 2. Write J_A=[T is contained in row A], and put l=L for t=1 and l=1 for t=2. Then the sum of J_A over all rows is at least l. The key lists t, e and a weight vector. Sum over T with |E∩T|=e, allowing both e=0 and e=t. Use the same occupancy indexing as in **local**, with T replacing S and the occupancy of E excluded. The score for each T is

    (z_F² + 38 z_F z_G) (37 J_H + J_E + J_F + J_G − l).

Averaging over H gives the incidence surplus in the second factor. It depends on E,T and the board, but not on the choice of F,G. Summing the first factor over F,G again gives 38 times a square. One cannot simply multiply arbitrary inequalities whose averages are nonnegative; here the order of averaging is essential.

## 5. Ordered repair tests (path)

This uses the greedy-order observation in [Ferber and Shapira, Claim 2.1](https://arxiv.org/pdf/1903.04968), with two fixed rows, prescribed colours at both ends, and a prescribed sequence of cells for the intermediate points. Here is the full argument.

Fix E,F with |E∩F|=i (zero score otherwise). The four cells in this section are **neither, E only, F only, both**, indexed by 0,1,2,3. Write D for their sizes. A key after the tag consists of i, four prefix counts b, then a list of cell indices. Independently permute the points in each cell. Take the first b_j positions in each cell as permanently red. For each successive cell index, mark its next position as a free point, in that order. Everything left is permanently blue. A key is valid only if no cell is overdrawn.

For this permutation count:

1. One endpoint error per row wholly in the permanent red set or wholly in the permanent blue set.
2. One pivot per ordered pair of rows A,B with intersection exactly one free point x such that the rest of A is permanently red or earlier in the free order, and the rest of B is permanently blue or later in that order. These are positional conditions; earlier points need not actually turn red.

**At least one error or pivot must occur.** Otherwise process the free points in order, assigning red unless that would complete a red row, in which case assign blue. With no endpoint error, there is no red row at the start or at the end. A cover forces a blue row B. Choose its earliest free point x, which exists since B is not permanently blue. A row A blocked red at x. Every other point of A is permanently red or earlier, and every other point of B permanently blue or later. In particular A and B intersect only in x. This is a counted pivot, a contradiction.

Let U(A) be the endpoint indicator, P(A,B) the pivot indicator, and Q(A,B)=P(A,B)+P(B,A). Use the following score **summed** over all product(D_j!) within-cell permutations:

    U(E) + U(F) + 38 U(G) − 1
    + Q(E,F) + 38 (Q(E,G) + Q(F,G)) + 38×37 P(G,H).

Conditionally on E,F, the expectation over G,H is exactly the error and pivot count minus one, summed over permutations. The final term uses only one orientation since G,H are already sampled in order. This gives a nonnegative expectation without assuming different pivots are independent.

For example, the key (path,4,7,0,1,2,0,0,0) fixes two rows sharing four points. Ten points start red, ten are blue and the three free points lie outside both rows. This key occurs at n=23.

**Counting without listing permutations.** For a pivot at a specified step in cell q, the common point must lie in q and occupy the specified position. In a cell of size d let δ=1 for q and 0 otherwise. Let y be the number of earlier positions including the permanent red prefix. If u other points of A and v other points of B belong to the cell, the number of permutations there is

    (y)_u (d−δ−y)_v (d−δ−u−v)!,

where (a)_b is a falling factorial, zero if b>a. Equivalently it is C(d−δ−u−v,y−u) y! (d−δ−y)!. Multiply over cells and sum over free steps. For an endpoint with k specified points required in a particular block of size a, the factor is (a)_k (d−k)!.

**Finding tests.** For a proposed distribution of quadruples, the expected endpoint cost depends only on the initial and final cell counts. The expected cost of a step depends only on the counts so far and which cell is next: within a cell the order is uniform. Thus one may minimise the expected count by a shortest path on the count vectors, increasing one coordinate at each step. The search can start and stop at any vector, charging the two endpoint costs. Its optimality is not needed for the proof. Only the explicit keys in the certificates matter.

## 6. Weighting whole orders (panel)

The greedy argument of §5 gives a fact about each individual order, before averaging. It allows us to test many orders with weights depending on the entire family, not just two preselected rows. Here is how to do that without needing a fifth row.

A panel key gives s,h followed by signed integer weights, with 2s+h=n. For **each of the n! permutations** take the first s positions as red, the next h as free, in order, and the last s as blue. No row is fixed in advance. Write B(π) for the total number of endpoint errors plus ordered pivots, minus one. For a cover, B(π)≥0 by the greedy argument.

For each row J record a, the number of its points permanently red, and b, the bit mask of the free positions belonging to J. The first free position contributes 1, the next 2, and so on. The list z is indexed in lexicographic order by (a,b), 0≤a≤5, 0≤b<2^h, 0≤5−a−popcount(b)≤s. Write z_J for the resulting number. We use

    B(π) (sum over J of z_J)² ≥ 0.

Specifically, let D(E,F,G,H;π) denote the two-line score in §5 for this permutation, without the within-cell sum. For fixed E,F,π the mean of D over G,H is B(π), irrespective of E,F. The **panel** score on the ordered quadruple is

    sum over π of (z_E² + 39 z_E z_F) D(E,F,G,H;π).

The first factor is not necessarily positive. Average over G,H first. Then the sum of that first factor over all ordered distinct E,F is 39 times the square of the total weight. This proves nonnegative expectation. In particular, this argument does not infer positivity from a product of two positive averages.

**Evaluation.** For a fixed E,F, partition positions by membership in those rows, in §5 order. For red cell counts b, a word of h cell indices, and the remaining blue counts c, there are

    (s! / product b_j!) (s! / product c_j!)

choices of the two endpoint cell words. Each permits all product D_j! permutations of the labels within cells. The weights z_E,z_F are fixed by the counts and free word. The first evaluator collects weighted contributions for endpoints and steps and uses the §5 counts. The second chooses a concrete prefix set by its cell counts, draws h individual points without replacement, and multiplies by (s!)². It groups by predecessor set and pivot point, so it can count events by subset choices. Both count full permutations with multiplicities.

## 7. Finite calculation

A quadruple up to relabelling points is determined by the sizes of its 16 membership cells. The first verifier lists triple keys as in §3, builds the eight cell sizes, then enumerates every possible occupancy a of five points for H, excluding the three rows already chosen. Every triple has a labelling putting its pair sizes in increasing order since permuting three rows induces all permutations of the three pairs. The vector (c−a,a) determines the quadruple; identify permutations of rows and sum the 24 scores with multiplicity. There are 966 unordered types at each order. In addition, summing n!/product(u_i!) over all distinct ordered cell vectors u gives exactly the falling factorial (C(n,5))_4, independently checking exhaustion.

A second implementation constructs ordered examples by recursively splitting each current cell when adding a row. It uses actual sets as bit masks, canonicalises by all intersection sizes and sums over distinct orderings with the appropriate stabiliser factor. It shares no project code with the first. It finds 14,951 ordered patterns at each order. The replay compares the rational scores on every ordered cell vector before symmetrisation as well as the maxima. The two implementations share the mathematical argument and certificate inputs; agreement does not replace independent review.

Maximum total weighted score over all types, summing 24 orders (the multipliers have arbitrary positive scale):

    21  −260058813532139690304442901467804729344
    22  −71814415951340980620812475531599190900378898403408050925862912
    23  −5781545176406050794285158808346960360393887785132293921701888
    24  −1430201692823070004509177115005858069618030548923522902831136768 / 525
    25  −157343548189346540267257705191493893961694893498974069042708480
    26  −8097481676725222079926081102679919034368
    27  −3461547655962327492916251543331647298469888 / 247
    28  −2233171180144787503841525290807944089174016 / 13

All eight are strictly negative, completing the exclusion of all covers with at most 40 rows. This does not exclude 41 rows.

## Replay

Run `sh review/check.sh` from the repository root with Python 3.9+ and assertions enabled. The first checker uses four/replay.py and shells/weights.py. The second is second.py. They need only the standard library and compute with integers and fractions. The driver compares all 119,608 ordered scores and the eight maxima. The stored replay.txt records expected output. These programs check the finite arithmetic; the mathematical justification above requires human review.

Optional discovery requires Python 3.10+, NumPy and SciPy. In a scratch copy, from review/search/, run python3 pair.py N 40 150 and, if a candidate appears, python3 export.py N 40, for N between 21 and 28. The search uses numerical linear optimisation and tests negative eigenvectors to propose weights. It may produce different results or fail to converge. The certificates in four/ do not depend on reproducing this search.
