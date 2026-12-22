#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Finish the largest checks in sequence even on machines with many CPUs.
for target in Census Maps FirstGrams FirstPredictors FirstSingles Terminal First \
    DensityGrams DensityPredictors DensitySingles DensityTerminal DensityChecks Affine \
    SecondGrams SecondPredictors SecondSingles SecondTerminal SecondChecks Second Star; do
  lake build --wfail "DirectedTriangle.$target"
done
lake build --wfail
lake env lean -DwarningAsError=true scripts/Controls.lean
lake env lean -DwarningAsError=true scripts/Consumer.lean
actual=$(lake env lean -DwarningAsError=true scripts/Axioms.lean)
printf '%s\n' "$actual"
expected=$(printf "'DirectedTriangle.%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" \
  Census.six Law.exclude Law.mean_predictor Law.filtered_predictor Upset.linear Upset.deficit \
  Law.regularize Law.transfer critical strict_of_regular_exclusion first_bound second_bound \
  first_sharp second_sharp second_minimal density_probability missing_coarse \
  missing_strict Graph.product_bound Graph.integer_bound Graph.rounding_bound short_cycle \
  Law.shared_six padded_star Predictor.paired_saving Second.strict_orbit \
  missing_pairs integer_floor \
  missing_full missing_sharp missing_diagonal missing_minimum Graph.unit_diagonal \
  missing_pairs_full diagonal_pairs Second.fork_totals Second.sign_flip \
  Law.source_moment source_bounds source_tendsto padded_star_full \
  Census.affine_mean Density.affineCoefficient_eq density_affine missing_affine missing_decimal \
  missing_deficit deficit_le_diagonal strict_of_missing affine_minimum Graph.unit_affine_diagonal \
  Graph.unit_shift Graph.shift_range Graph.unit_optimized Graph.unit_comparisons \
  affine_pairs deficit_pairs Density.fan_total Density.uniform_score Density.fan_stars \
  Density.star_increment Density.star_obstruction)
if [[ "$actual" != "$expected" ]]; then
  echo "Unexpected axiom report" >&2
  exit 1
fi

if [[ -n ${STATEMENT_LINT:-} ]]; then
  # Inspect the graph-level statements with the relation and sums written out.
  python3 "$STATEMENT_LINT" run --strict --project . --module DirectedTriangle \
    --decl DirectedTriangle.strict_of_regular_exclusion:9 \
    --decl DirectedTriangle.first_bound:0 \
    --decl DirectedTriangle.second_bound:0 \
    --decl DirectedTriangle.first_sharp:0 \
    --decl DirectedTriangle.second_sharp:0 \
    --decl DirectedTriangle.missing_pairs:13 \
    --decl DirectedTriangle.missing_pairs_full:13 \
    --decl DirectedTriangle.diagonal_pairs:13 \
    --decl DirectedTriangle.affine_pairs:13 \
    --decl DirectedTriangle.deficit_pairs:13 \
    --decl DirectedTriangle.integer_floor:9 \
    --decl DirectedTriangle.short_cycle:7 \
    --decl DirectedTriangle.second_minimal:0
fi
