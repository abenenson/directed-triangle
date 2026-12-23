# Directed triangles and minimum outdegree

[![Lean CI](https://github.com/abenenson/directed-triangle/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/directed-triangle/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/directed-triangle)](https://github.com/abenenson/directed-triangle/releases/latest)

**Among finite nonempty oriented graphs without directed triangles, the supremum of minimum outdegree divided by order is strictly below 0.337498997.**

An oriented graph has no loops or opposite arcs. Transitive triangles are
allowed. The conjectured bound is one third. For comparison, the preprint
[Weighted missing pairs and directed triangles](https://github.com/ZDMW5147/weighted-missing-pairs/tree/ded61d577c5a43492303aa4a4e542c11800e570d)
reports a strict bound of 0.3377.

[Paper (PDF)](paper/directed-triangle.pdf) · [TeX source](paper/directed-triangle.tex) · [Proof guide](NOTE.md) · [Citation](CITATION.cff) · [Preprint DOI](https://doi.org/10.5281/zenodo.25572803) · [Software DOI](https://doi.org/10.5281/zenodo.25572392)

## Weighted missing pairs

The weighted result applies at every order. Give the vertices nonnegative
real weights, zero outside a nonempty set. Suppose $k$ is a positive lower
bound on the out-weight of every vertex in the set. Then the total weight
$h$ of ordered missing pairs of distinct vertices is **strictly greater
than $2.642083k^2$**. In fact $h\gt C'k^2$ at the full
[certified coefficient](NOTE.md#consequences) $C'\approx 2.64208312447$.

Let $D_i$ be the out-weight at vertex $i$ and
$\lambda=\min_{i\in T}(D_i+w_i/3)$ on the designated set $T$.
For every $0\le l\le\lambda$, only vertices below $l$ need a correction.

$$C'l^2\le h+3\sum_{i\in T}\max(l-D_i,0)^2\le h+\tfrac13\sum_i w_i^2.$$

For unit weights on all $n$ vertices and minimum outdegree $k$, take
$l=k+s$ with $0\le s\le 1/3$. Each deficit is at most $s$. Optimizing
the resulting bound in terms of $n$ and $k$ gives $h\ge (3nC'/(3n-C'))k^2$.

## Using the library

To use v1.0.0 with Lean 4.36.0, add this entry to `lakefile.toml`.

```toml
[[require]]
name = "directed_triangle"
git = "https://github.com/abenenson/directed-triangle.git"
rev = "v1.0.0"
```

Use `import DirectedTriangle.Graph` for the definitions alone.
The following file uses the full library.

```lean
import DirectedTriangle
open DirectedTriangle

example : cStar < 33789898 / 100000000 := first_sharp
example : cStar < 337498997 / 1000000000 := second_sharp
example : cStar < 337899 / 1000000 := first_bound
example : cStar < 337499 / 1000000 := second_bound

example {V : Type} [Fintype V] [Nonempty V] (G : Graph V)
    (hn : 1 < Fintype.card V) :
    1000000 * G.minOut < 337499 * (Fintype.card V - 1) :=
  G.integer_bound hn

example {V : Type} [Fintype V] {G : Graph V} {s : Finset V}
    {w : V → ℝ} {k : ℝ} (hw : Supported s w) (hk : 0 < k)
    (hf : ∀ i ∈ s, k ≤ out G w i) :
    Density.affineCoefficient * k^2 < missing G w ∧
    2642083 / 1000000 * k^2 < missing G w :=
  ⟨missing_affine hw hk hf, missing_decimal hw hk hf⟩

example {V : Type} [Fintype V] {G : Graph V} {s : Finset V} {w : V → ℝ}
    {l : ℝ} (hw : Supported s w) (hl : 0 ≤ l)
    (hf : ∀ i ∈ s, l ≤ out G w i + w i / 3) :
    Density.affineCoefficient * l^2 ≤ missing G w + 3 * ∑ i ∈ s, (max (l - out G w i) 0)^2 :=
  missing_deficit hw hl hf

example {V : Type} [Fintype V] (G : Graph V) {s : Finset V}
    {w : V → ℝ} (hw : Supported s w) :
    Density.affineCoefficient * (s.inf' hw.inhabited (fun i ↦ out G w i + w i / 3))^2 ≤
      missing G w + (∑ i, w i ^ 2) / 3 :=
  affine_minimum G hw

example {V : Type} [Fintype V] [Nonempty V] (G : Graph V) :
    Density.affineCoefficient * ((G.minOut : ℝ) + 1 / 3)^2 - Fintype.card V / 3 ≤
      missing G (fun _ ↦ 1) :=
  G.unit_affine_diagonal

example {V : Type} [Fintype V] [Nonempty V] (G : Graph V) :
    let n : ℝ := Fintype.card V
    let C := Density.affineCoefficient
    3*n*C / (3*n-C) * (G.minOut : ℝ)^2 ≤ missing G (fun _ ↦ 1) :=
  G.unit_optimized
```

For an arc relation, start with [`affine_pairs`](DirectedTriangle/Finite.lean).
It takes asymmetry and the exclusion of directed triangles explicitly
and gives both strict bounds for a positive floor, with the sums written
out. Use `deficit_pairs` for the corrected floor and `integer_floor` for
the integer comparison.

For a `Graph`, use [`missing_affine` and `missing_decimal`](DirectedTriangle/Second.lean).
These supersede the weaker bounds `missing_coarse`, `missing_strict`,
`missing_full` and `missing_sharp`. Likewise, `affine_pairs` supersedes
`missing_pairs` and `missing_pairs_full`.

## Proofs

Each proof excludes a fixed rational degree $10^{-12}$ below the stated
bound, uniformly in the graph order. These are chosen working values.
We make no claim of optimality for either score. The [definition of the
supremum](DirectedTriangle/Graph.lean) uses unweighted finite graphs.

| Proof | Six-draw scores | Nonzero records |
| --- | --- | ---: |
| [0.33789898](DirectedTriangle/First.lean) | One regular score | 5,224 |
| [0.337498997](DirectedTriangle/Second.lean) | Density, then regular | 6,114 + 4,924 |

The proofs share infrastructure. The second proof does not assume the
first bound. Its density score bounds missing pairs on supports smaller
than a minimal counterexample. The regular score uses this estimate inside
neighborhoods selected by the first five draws. Given the first four
draws, the fifth and [sixth](DirectedTriangle/Local.lean) supply independent
predictions. The sixth also tests the selected neighborhood.
[Changing one product to an individual square](DirectedTriangle/Witness.lean)
turns the full permutation sum positive on a particular acyclic sample.
This test keeps all coefficients fixed.

[Bondy's product](DirectedTriangle/Product.lean) gives the integer
inequality above. For orders through 83 it forces minimum outdegree below
one third of the order. The [weighted proof](DirectedTriangle/DensityBound.lean)
counts missing pairs of sample positions to improve the density margin
after the regular argument removes the restriction on order. A four-cycle
substitution and a transitive splitting give the deficit bound and
explain why the full coefficient is strict. Adding either
[centered star test](DirectedTriangle/Star.lean) alone worsens the best
uniform margin of the fixed density score. Joint optimization remains open.

## Verification

Run `bash scripts/check.sh` with [Lean 4.36.0](lean-toolchain) and the
[pinned Mathlib](lake-manifest.json). Allow about an hour for a first
build with Mathlib available. The Lean kernel checks coverage by 6,583
six-position graphs, the square factorizations and every score bound.
The script also runs a [consumer](scripts/Consumer.lean) that restates
the supremum and [controls](scripts/Controls.lean) for malformed inputs. The [axiom audit](scripts/Axioms.lean)
expects only `propext`, `Classical.choice` and `Quot.sound`.

For optional checks, set `STATEMENT_LINT` to the statement linter's
Python entry point when running the script, or run
`python3 scripts/sources.py` to compare the JSON score expansions with
the stored factors and local rules. Lean checks the supplied coverage,
deletion and upper tables. The proofs require neither Python nor a solver.

## License and attribution

The original Lean code and scripts are licensed under
[Apache-2.0](LICENSE). The certificates adapt data from Nakamoto Umaru, Peiwei Wu
and Qian Peng. See the [attribution](NOTICE) and [data license](DATA-LICENSE).
