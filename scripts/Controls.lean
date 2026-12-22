import DirectedTriangle.Finite
import DirectedTriangle.Star
import DirectedTriangle.DensityTerminal
import DirectedTriangle.Product
import DirectedTriangle.SecondScore
import DirectedTriangle.Witness

open DirectedTriangle

-- Data syntax must leave both names available to clients.
def hexPage := 7
def gramData := 11
example : hexPage + gramData = 18 := rfl

-- The paper's empty-word comparison, including the offset of a single ordered score.
example : 120 * (Second.score.rows.value 0 % 2^192) +
    14924103752235328340248970473857744600000000 = 120 * Census.rowBias := by
  decide +kernel

example : Census.SecondUpper 0 0 + 14924103752235328340248970473857744600000000 =
    2^190 := by decide +kernel

example : ∀ i : Fin 6, Census.parent (Census.del5 0 i) = 0 ∧
    Census.columnId (Census.del5 0 i) = 0 := by decide +kernel

-- Lowering this tight entry by one must fail the actual prefix check.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
example : Second.score.rows.upperCheck
    (fun k z ↦ if k = 0 ∧ z = 0 then Census.SecondUpper k z - 1
      else Census.SecondUpper k z) 0 = false := by
  decide +kernel

-- A demand for one more unit of 10^42 in the density margin fails here.
example : 6 * 2^190 < Census.densityTotal 4654 + 1019 * 10^42 := by decide +kernel

-- Changing the fifth column changes the coefficient and the required generator.
example : Second.rule796.coeff 6 ≠ Second.rule796.coeff 8 ∧
    (Second.rule796.inner 6).F ≠ (Second.rule796.inner 8).F := by decide +kernel

-- The first excluded order in each congruence class.
example : smallOrder 81 ∧ smallOrder 241 ∧ smallOrder 161 ∧
    ¬smallOrder 84 ∧ ¬smallOrder 244 ∧ ¬smallOrder 164 := by
  unfold smallOrder
  decide +kernel

-- At k = 0 the strict weighted conclusion fails, even on one vertex.
example : ¬ (1321 / 500 * (0 : ℝ)^2 <
    missing (V := Unit) ⟨fun _ _ ↦ False, by simp, by simp⟩ (fun _ ↦ 1)) := by
  simp [missing, ind]

-- The n > 1 premise is essential to strictness of the integer bound.
example : ¬ (1000000 * 0 < 337499 * (1 - 1) : Prop) := by decide +kernel

-- A misplaced substitution at an absent root word would leave the score negative.
example : Second.changed 265 = Second.predictors 265 := rfl

-- The exact difference rejects a one-unit error, including a forgotten row bias.
example :
    Law.orbit (Second.substituted.score Second.fork).tuple id -
      Law.orbit (Second.score.score Second.fork).tuple id =
        24 * 465231223033889163975852032 * scale * (90215 / 1000000 : ℝ)^2 := by
  rw [Second.fork_totals.1, Second.fork_totals.2]
  norm_num [scale]

-- The last copy has degree zero when all mass is at the source and L = 1.
-- Using the left endpoints would give one.
example : sourceSum 1 1 = 0 ∧ 0 < sourceLimit 1 := by
  norm_num [sourceSum, sourceLimit, Finset.sum_range_one]

-- The entire retained bonus still falls short of the next millionth.
example : ¬ (2642005 / 1000000 ≤ Density.coefficient) :=
  Density.coefficient_range.2.not_ge

-- A singleton falsifies the corrected floor with the diagonal omitted.
example : missing (V := Unit) ⟨fun _ _ ↦ False, by simp, by simp⟩ (fun _ ↦ 1) <
    Density.coefficient * (0 + 1 / 3)^2 := by
  simp only [missing, ind, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero,
    Finset.sum_const_zero]
  have h := Density.coefficient_range.1
  linarith

-- A single missing position pair is essential at row 4429.
example : Census.blanks (Census.level6.get 4429) = 1 ∧
    120 * 2^190 < 20 * Census.densityTotal 4429 + 21780 * 10^42 := by
  decide +kernel

-- Repeated draws still yield all fifteen missing position pairs on a singleton.
example : Census.blanks 0 = 15 := by decide +kernel

example : ¬ (2642084 / 1000000 ≤ Density.affineCoefficient) :=
  Density.affineCoefficient_range.2.not_ge

-- Neither the full strict inequality nor a free corrected floor holds at zero degree.
example : let G : Graph Unit := ⟨fun _ _ ↦ False, by simp, by simp⟩
    ¬ (Density.affineCoefficient * (0 : ℝ)^2 < missing G (fun _ ↦ 1)) ∧
    missing G (fun _ ↦ 1) < Density.affineCoefficient * (1/3)^2 := by
  norm_num [missing, ind, Density.affineCoefficient]

-- An inactive deficit must contribute zero. Squaring the signed difference would not.
example : (max ((1:ℝ) - 2) 0)^2 < (1 - 2 : ℝ)^2 := by norm_num

-- The optimized factor has positive denominator even at the singleton.
example : 0 < 3 * (1 : ℝ) - Density.affineCoefficient := by
  linarith [Density.affineCoefficient_range.2]

-- A zero multiplier, or centering at the fan frequency, gives no strict change.
example (a b : ℝ) :
    Law.orbit (Density.withStar 0 b Density.fan) id = -(Census.tight : ℝ) ∧
    Law.orbit (Density.withStar a (1/6) Density.fan) id = -(Census.tight : ℝ) := by
  rw [Density.star_increment, Density.star_increment]
  norm_num
