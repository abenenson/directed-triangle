# Sampling and induction

For an asymmetric relation without directed triangles, write $A$ for the
arc matrix. The ordered missing mass is $w^T(J-I-A-A^T)w$. Sampling two
vertices independently instead assigns the diagonal to the event that
neither arc occurs. Keeping these two conventions separate is important
when restoring deleted arcs.

## Critical support

Fix a positive threshold $d$ and take a smallest feasible order among
real probability weights with every out-weight at least $d$. Every vertex
has a predecessor. Deleting a vertex with none would preserve all remaining
out-weights. The remaining mass would still be positive and at most one,
so normalization would give a smaller feasible order.

To regularize, split each target vertex into copies indexed by a vector
of independent bits. For source $i$ of out-weight $D_i$, retain its arcs to
copies with bit $i$ set, with probability $d/D_i$. Each copy of that
source sees exactly $d$. The construction uses finitely many copies and
does not require rounding.

For fixed roots let $P(y)$ collect roots pointing to $y$, and $L(y)$
collect roots to which $y$ does not point. A monotone test on the two
sets gives a neighborhood $U$ and a larger envelope $E$. Every successor
of $U$ lies in $E$. If $U$ meets every original cell, use an original
predecessor of the cell of $y$ and a selected copy $z$ there. Then
$P(z) \subseteq L(y)$, so $E$ is everything. This suffices for the linear
test. A common required root excludes its own cell, allowing the stronger
hole bound by restoration and aggregation on a smaller support.

## Averaged predictor

Fix four roots. Let $H^2$ equal the hole probability of an outer set times
the multiplier $\alpha$ in $k^2\le\alpha h$, with $H \ge 0$. Each fifth
draw $x$ with $r(x)\gt 0$ selects a witnessed inner neighborhood contained
in the outer set. The inner neighborhood must itself have the local
hole estimate. A common required root gives it after trimming, and the
density step has it on all subsets. Writing $s_x$ for the mass of the
inner envelope outside that neighborhood, we get $t-s_x \le H$.
The conditional expectation of the score given the four roots is at least

$$H^2-2H \mathbb E r+(\mathbb E r)^2.$$

Here both means are conditional on the roots. Given those roots, the
fifth and sixth draws supply independent predictions. The sixth also
tests the outside event for the fifth, which is valid by linearity.

[Shared](DirectedTriangle/Shared.lean) allows several outer sets. Charge a
pair once if it has neither arc and lies inside at least one outer set.
This event dominates the hole of any active inner choice. On the uniform
four-cycle two opposite singleton sets cost $1/8$, while taking their
union costs $1/4$. The three scores below use the single-set version.

## Finite coverage

The [tables](DirectedTriangle/Tables.lean) supply graph words and
extension witnesses as untrusted inputs.
Each prefix of order $n$ receives all $3^n$ columns. A rejected column
must exhibit a directed triangle, and an accepted one must give a
bijection preserving and reflecting every arc. The checked sizes at
orders two through six are 2, 6, 32, 317 and 6,583. Coverage suffices
even if two listed words are isomorphic. The orbit sum ranges over all
permutations of positions, including stabilizers.

## Strictness and integer checks

For the first bound use $d=337898979999/10^{12}$ and
$\alpha=12759/25000$. On smaller supports the initial missing-pair
bound follows from $d\leq\alpha(1-d)$. A feasible regular law would
have a nonnegative expected score by the local inequalities, conditional
squares and nested rules. For each possible outcome, the sum over the
720 permutations is strictly negative. Independent draws have a
permutation-invariant distribution, giving a contradiction. Thus every
finite ratio is bounded above by $d$, and so is their supremum.

[Gram](DirectedTriangle/Gram.lean) checks proposed matrices against
integer factors. [Stage](DirectedTriangle/Stage.lean) connects score
vectors to real averages. Each vector packs the 243 possible last
columns into separate digits, with checked bounds preventing carries.
[FirstChecks](DirectedTriangle/FirstChecks.lean) compares the sum over
120 prefix permutations against the proposed upper table, for each
of the 317 prefixes and every legal last column. [Maps](DirectedTriangle/Maps.lean)
checks all six choices of the last position and
[Terminal](DirectedTriangle/Terminal.lean) checks strict negativity
of the six upper bounds added together for every representative.

## The density step

For the stronger bound set $d=337498996999/10^{12}$. We need
$k^2\leq(379/1000)h$ on smaller supports, where $h$ denotes ordered
off-diagonal missing mass and $k$ is the positive out-weight floor.
Scale to $k=1$. At the smallest offending order, minimize $h$.
[Minimum](DirectedTriangle/Minimum.lean) justifies compactness by
capping weights at one. All weights $x_j$ and missing masses $z_j$ at
individual vertices are positive. By [separation](DirectedTriangle/Multipliers.lean)
there are nonnegative multipliers $p_i$ supported on vertices of
out-weight one with
$$\sum_i p_i=h,\qquad \sum_{i\to j}p_i=z_j.$$

Write $M=\sum_j x_j$ and $D_j$ for out-weight. Take a tight predecessor
$i$ of $j$, which exists since $z_j\gt 0$. The directed triangle condition
gives $x_j+D_j\leq 1+z_i$. Every predecessor of $i$ either points to
$j$ or is a distinct nonneighbor of $j$, so
$z_i\leq z_j+p(Z_j)$ for the set $Z_j$ of such nonneighbors.
The weighted sum of $p(Z_j)$ equals $\sum_i p_i z_i\leq h^2/2$ by
asymmetry. Expanding the square of $M$ gives the
[ceiling](DirectedTriangle/Ceiling.lean)

$$M^2\leq 2M+3h+h^2,\qquad M\lt 5\quad\text{if }h\leq2.643.$$

Set $t=9099/50000$. Multiply weights by $t$, place the remaining
mass at a new source, then replace every vertex by an ordered chain
of 100,000 equal copies. Any selected set inherits the smaller-support
estimates by aggregating in each cell and using its last selected
copy for the degree floor. The source adds no missing pairs. Distinct
copies of one cell are comparable. Consequently the probability of
neither arc is at most
$$t^2h+1/100000\leq (66/25)t^2\quad\text{when }h\leq1000/379.$$

The [density score](DirectedTriangle/DensityScore.lean) excludes this
case. It uses $\alpha=64/125$ and a floor $t$. On each nonempty $U$
a common internal floor $k$ satisfies $k\leq 0.33827 \mu(U)$.
Individual degrees can exceed this bound. The unrestricted bounds
permit witnessed inner sets without a common root. The [density comparisons](DirectedTriangle/DensityChecks.lean)
give the [smaller-support estimate](DirectedTriangle/Auxiliary.lean).
The [regular comparisons](DirectedTriangle/SecondChecks.lean) then
use this estimate for sets with common roots. This excludes the fixed
degree $d$ and places the supremum below $337498997/10^9$.

## Consequences

For a positive floor, use [`affine_pairs`](DirectedTriangle/Finite.lean)
with an arc relation, or `missing_affine` and `missing_decimal` with
a graph. These supersede the earlier uniform-margin bounds below.
We derive those first to show where the affine comparison gains strength.

The [weighted exclusion](DirectedTriangle/Exclusion.lean) started with an
arbitrary law. Normalizing a feasible vector now gives a contradiction at
every order. Thus any proposed failure of a global missing-pair bound
can be reduced to a minimum as above. Let $g$ be the proposed upper
bound on its unit-floor cost. For $g\le2.643$ and any positive chain
length $L$, the [quantitative comparison](DirectedTriangle/DensityBound.lean)
gives

$$\frac{66}{25}t^2+\frac{1018\cdot10^{42}}{720WS}
 \le \chi_V \le t^2 g + 1/L.$$

Here $W=48304729532165456530505728$ is the objective weight and
$S=441\cdot10^{18}$. The lower bound uses just the floor and subset
bounds. The six upper entries after removing their biases sum to at most
$-1018\cdot10^{42}$. The [orbit estimate](DirectedTriangle/DensityMargin.lean)
divides this by 720, and every term except the objective has nonnegative
expectation. Taking $1/L\lt t^2(66/25-g)$ excludes $g\lt 66/25$. The retained
margin excludes even $g=1321/500$ at $L=10^7$. Scaling back gives
$h\gt 2.642k^2$ on every nonempty support with nonnegative weights vanishing
off it and a common positive out-weight floor $k$.

Allowing arbitrary $L$ retains the entire margin. Put
$$C_0=\frac{66}{25}+\frac{1018\cdot10^{42}}{720WSt^2}.$$
If $g=h/k^2\lt C_0$, then $g\lt 2.643$ and we can choose $1/L\lt t^2(C_0-g)$.
This contradicts the comparison. Thus $h\ge C_0k^2\gt 2.642004k^2$. The
[public results](DirectedTriangle/Second.lean) are `missing_full` and
`missing_sharp`. This calculation by itself gives only a weak
inequality at $C_0$.

The [affine comparison](DirectedTriangle/Affine.lean) uses the same
score. Count unordered pairs of distinct positions with neither arc,
even if the sampled vertices agree. Write $m$ for this count, $Z=10^{42}$
and $T_K$ for the sum of the six upper entries before removing their
biases. Every row satisfies
$$20T_K+21780Z\le120\cdot2^{190}+471Zm.$$
The fifteen pairs each contribute $\chi_V$ in expectation. With
$B_s=720WS$, the mean of the objective gives
$$20B_s((66/25)t^2-\chi_V)\le-21780Z+7065Z\chi_V.$$
Solve for $\chi_V$ and let the collision error go to zero as above.
The resulting coefficient is
$$C'=\frac{20B_s(66/25)t^2+21780Z}{(20B_s+7065Z)t^2}
=\frac{444398045759572614514760223183872}{168199872912209734352223517600425}.$$
It lies strictly between 2.642083 and 2.642084. The deficit argument
below explains why even $h\gt C'k^2$ holds. Use `missing_affine` or
`missing_decimal`.

The [star test](DirectedTriangle/Star.lean) uses a further property of
the padded law. Source copy $i$, numbered from one, sees mass $1-is/L$
for $s=1-tM$. As $s\gt 0.0901$, the first $\lfloor 0.05L/s\rfloor$ copies
have combined mass at least $0.05-1/L$ and out-weight at least $0.95$.
The probability of five arcs out of position one is the fifth moment
of out-weight, hence at least $(0.05-1/L)0.95^5$. Summing over the
whole source cell with $\Delta=s/L$ gives its exact contribution
$$R_L=\Delta\sum_{i=1}^L (1-i\Delta)^5.$$
The left and right sums differ by $\Delta(1-(1-s)^5)\le1/L$ and
bracket $(1-(1-s)^6)/6$ by telescoping sixth powers. `source_tendsto`
proves convergence. `padded_star_full` bounds the full moment below by
$(1-0.9099^6)/6-1/L$. Neither star test enters the three scores.

For the density score, row 4654 (word 106500693) has three missing
position pairs. Its exact sum over the 720 orders is
$-1018387304474937730648789498916057666944000000$.
[Six exact sums](DirectedTriangle/Slices.lean) give this value before
upper comparison. It equals the largest upper sum after bias removal.
One vertex sees the other five, so a star centered at position one
occurs in 120 orders. Each finite centering $b$ above is below $1/6$.
Adding a positive weight $a$ raises the sum by $a(120-720b)$ and worsens
the best uniform margin. This leaves joint optimization open.

[Bondy's lexicographic product](DirectedTriangle/Product.lean) gives
$\delta^+(G)\le(n-1)c_*$ by taking the supremum in the graph substituted
at each vertex. The singleton has minimum outdegree zero. For $n\gt 1$ the
integer inequality $10^6\delta^+(G)\lt 337499(n-1)$ forces degree below
$\lceil n/3\rceil$ through 81, 241 and 161 for residues 0, 1 and 2.
These are the cutoffs for that comparison. For loopless digraphs the
alternative to an orientation is a digon.

[Wu and Peng](https://github.com/zxcipo753/caccetta-haggkvist-farkas-bound-033793/blob/a5dce16ae724712e7fb01d1358c1cdc8ddffc559/main.tex#L745-L770)
obtain $\min_i(D_i+c_{\ast}w_i)\le c_{\ast}\sum_i w_i$ for positive weights.
Accounting for the change in missing mass as well gives the
[diagonal correction](DirectedTriangle/Finite.lean).
Split each weight $w_i$ equally among four copies in a directed cycle.
Each copy gains $w_i/4$ in out-weight, leaving $D_i+w_i/3$ unchanged
after correction. The new missing mass in that cell is $w_i^2/4$,
exactly the drop in the diagonal term. After $j$ steps the largest
weight has fallen by a factor $4^j$. The ordinary floor thus approaches
$\lambda=\min_{i\in T}(D_i+w_i/3)$ and $h+\sum_i w_i^2/3\ge C'\lambda^2$.

For $0\le l\le\lambda$, reserve $r_i=3\max(l-D_i,0)$ on the designated set
and zero elsewhere. Replace each vertex by a transitive chain with last
mass $r_i$ and $L$ earlier equal shares of $w_i-r_i$. All designated
copies have corrected out-weight at least $l$. The chains add no missing
pairs. Their charge is $\sum_i(r_i^2+(w_i-r_i)^2/L)/3$. Taking the limit
gives
$$h+3\sum_{i\in T}\max(l-D_i,0)^2\ge C'l^2.$$
At a positive floor $k$, restrict to the $n$ positive weights and choose
$\epsilon\gt 0$ with $3\epsilon\le\min_i w_i$ there and $3n\epsilon\le C'k$.
The bound at $l=k+\epsilon$ gives $h\ge C'(k+\epsilon)^2-3n\epsilon^2\gt C'k^2$.

For unit weights take $k$ to be the minimum outdegree and put $l=k+s$
with $0\le s\le1/3$. Since $D_i\ge k$, every deficit is at most $s$.
[`Graph.unit_shift`](DirectedTriangle/Finite.lean) charges $3ns^2$ in
place of the actual correction. `Graph.unit_optimized` maximizes the
resulting lower bound $C'(k+s)^2-3ns^2$ using only $n$ and $k$. The product
bound gives $C'(k+1/3)\le n$, so the optimum $s=C'k/(3n-C')$ is feasible
even for the singleton. The result $h\ge (3nC'/(3n-C'))k^2$ dominates
both endpoints $C'k^2$ and $C'(k+1/3)^2-n/3$. It improves strictly on
the first for $k\gt 0$.

## Data and verification

The [first list](data/first.json) has 5,224 nonzero records. The
[second list](data/second.json) has 6,114 for the density test and
4,924 for the final regular test. A record is a square row, a nonzero
linear coordinate, an extra neighborhood rule or an objective. The
lists retain the original endpoints 0.337899 and 0.337499. Use the
working degrees above when evaluating regular tests, including their
internal degree coefficients $b=t=d$. The density parameters stay fixed.

### Reading one ordered sample

Section 6.2 of the paper uses the same score in two comparisons. To
reconstruct $F$, expand the compact records as below and evaluate them
on the ordered sample. To read the first comparison, fix a five-position
prefix $P$ and last column $z$. The stored entry $b_{P,z}$ represents
$U(P,z)=b_{P,z}-2^{190}$, an upper bound on the sum over the 120 orders
of the prefix. The second comparison sums six such bounds, one for each
choice of last position. Record and table indices start at zero.

Use positions 1 to 6 in this guide, with $X=5$ and $Y=6$. The authoritative
expanded terms are in [First](DirectedTriangle/FirstScore.lean),
[Density](DirectedTriangle/DensityScore.lean) and
[Second](DirectedTriangle/SecondScore.lean). Their integer score $F$ is
$S$ times a sum with the supplied integer weights. Do not divide by the
JSON `scale` field. It describes the normalization of the input weights.

| Tag | Conditioning positions and remaining tests |
| --- | --- |
| `d`, `i` | Use the first five positions. Test $1\to Y$ minus $t$, or the linear neighborhood rule at $Y$. |
| `c` | Use the first four positions. The fixed prediction tests the outside event at $X$ and the hole at $(X,Y)$. |
| `S` | Use 0, 2 or 4 roots, followed by two consecutive blocks of equal size 3, 2 or 1. Take the corresponding Gram entry. |
| `D`, `I` | Use 1 or 3 roots, followed by two blocks of size 2 or 1. Multiply the Gram entry by the specified root's degree test or a linear test at $Y$. |
| `C` | Use roots 1 and 2, singletons 3 and 4 for the Gram entry, then a fixed prediction on $(X,Y)$. |
| Extra | A null payload gives a five-root linear test at $Y$. A predictor uses four roots and columns for $X,Y$. |
| Density objective | $W((66/25)t^2-H_V(v_1,v_2))$ in units of $S$. |

Each term in the compact list gives its tag, fixed root count, selector,
pattern size, rational tangent, labels and rows. The selector for a
degree test is a one-based position. An integer neighborhood selector
$o$ selects the intersection of the first $o$ successor sets. A list
gives generator masks, using bit $i-1$ for position $i$. A generator
requires all its bits, and any one generator suffices.

Within a pair $i\lt j$, the two-bit field is 1 for $i\to j$, 2 for
$j\to i$ and 0 otherwise. Compact labels use lexicographic pair order,
least significant first. [Decoding](scripts/factors.py) changes to
increasing $j$ then $i$ for the expanded graph word. For each coordinate
permute the labels after the fixed roots and retain each distinct
labelled pattern once. A lower-case term assigns the signed or unsigned
entry of its single row to that pattern. A factor row has a leading
metadata entry 1. Ignore it and use the remaining entries in label
order, with unlisted coordinates zero. Take dot products over rows.
The index within a block is ternary, least significant digit first.
For one new vertex use the roots in order. On three vertices use pairs
13, 23, 12 and on four with two roots use 14, 24, 34, 13, 23. These
positions are local to the roots and one block.

Extra words already use prefix order. A predictor gives weight, root
word, outer generators and a payload. A list payload uses the mean rule
and repeats the outer family for each inner choice. In an object payload,
a positive or negative flag selects the indicated outgoing event or
its complement. Specifically, flag $i$ requires an arc from root
$i$ to $X$, and flag $-i$ requires its absence, for $i\gt0$. The object
also supplies the inner generators and predictions by column.
With flag zero use the mean rule if requested and the
individual square otherwise. Unlisted columns have zero prediction.
In both payloads the key is a two-bit column with root $i$ at bit
offset $2(i-1)$. Convert to ternary for expanded lookup only. Multiply stored millionths
by 21 to express predictions in units of $1/21000000$. Convert fixed
rational tangents to this same unit.

For instance, zero-based extra record 796 in the second regular score
is predictor 61 at word 265, counting from zero. Packed columns 8 and
10 give indices 6 and 8, generator masks 19 and 3, and predictions
0.123557 and 0.081179. [Witness](DirectedTriangle/Witness.lean) verifies
the actual lookup and a strict saving over all orders of this sample.
For each pair of orders the saving is the squared prediction difference
times $S$ and the record weight.

A second example changes the sign of the whole sum. At representative
6533 (word 357912576) vertices 1 through 4 point to 5 and 6, and 5
points to 6. Extra record 1101 is predictor 140 at word 1344. The
packed columns 128, 85, 149 give ternary indices 54, 40, 67 and
predictions 0, 0.090215, 0. Change only that mean gate to plain.
`Second.fork_totals` evaluates both scores exactly using the checked
deletions and the packed values before upper comparison. With four
copies of row 308 column 216 and one each of row 283 columns 202 and
121, the sums are

- Original $-75033810255278537276515684826454818742650112$
- Modified $40000211726304718179032294563652907434057349888$

`Second.sign_flip` proves failure for this substitution with the
coefficients fixed. Reoptimizing the score is a separate question.

[The consistency check](scripts/sources.py) expands the factors and
local rules again and compares them with the Lean inputs. Lean checks
the supplied prefix and deletion proposals. The upper tables are
separate integer proposals. Each entry has bias $2^{190}$, and a
terminal sum must be strictly below six times this bias. The proof
requires only the checked inequalities, independent of how the upper
entries were selected. Specifically, the script checks the Factors,
Local, Singles and Predictors files of each stage. The upper, coverage
and deletion tables are outside its scope.

For a reproducible check take the edgeless six-position graph. In the
second regular list, sum squared entries at label zero separately in
the unconditional and linear product blocks. This gives
$A=2315507403963013932078754$ and $B=16265164003548599099$.
The degree coefficient there is $C=6861650590919833625296896$.
No other term contributes. With $d=337498996999/10^{12}$,

$$120F=120S(A+B(1-d)-Cd)=-14924103752235328340248970473857744600000000.$$

This equals the low 192 bits of the first page in
[SecondUpper](DirectedTriangle/SecondUpper.lean) minus $2^{190}$.
Each of the six deletions selects prefix 0 and column 0. Thus six
times this number is the comparison for all 720 orders.

## Sources

The weighted minimization and witnessed intersection tests draw on Wu
and Peng, [Directed triangles at minimum outdegree 0.33793n](https://github.com/zxcipo753/caccetta-haggkvist-farkas-bound-033793/tree/a5dce16ae724712e7fb01d1358c1cdc8ddffc559).
The adapted data retain the [attribution](NOTICE) and [license](DATA-LICENSE).
See also Umaru, [Triangle bounds for the Caccetta–Häggkvist conjecture](https://doi.org/10.5281/zenodo.24853002),
and Hladký, Král’ and Norin, [Counting flags in triangle-free digraphs](https://arxiv.org/abs/0908.2791).
The product argument is due to [Bondy](https://doi.org/10.1016/S0012-365X%2896%2900162-8).
