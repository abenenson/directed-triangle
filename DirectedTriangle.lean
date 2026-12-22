module
public import DirectedTriangle.Critical
public import DirectedTriangle.Six
public import DirectedTriangle.Census
public import DirectedTriangle.First
public import DirectedTriangle.Second
public import DirectedTriangle.Finite
public import DirectedTriangle.Shared
public import DirectedTriangle.Star
public import DirectedTriangle.Witness

/-! # Directed triangle thresholds

Import `DirectedTriangle.Graph` for the basic definitions alone. This umbrella also includes
the certified scores, `first_sharp` and `second_sharp` for the supremum, and `missing_affine`
and `missing_decimal` for ordered missing mass. See `missing_deficit`, `affine_minimum` and
`Graph.unit_optimized` for the diagonal correction. For finite orders use
`Graph.integer_bound` and `short_cycle`. Relation interfaces are in `DirectedTriangle.Finite`.

`Second.sign_flip` tests a single gate change in the full regular score.
`padded_star_full` counts the contribution from the entire source chain.
`Density.star_obstruction` tests both centerings at the worst uniform density row.
-/
