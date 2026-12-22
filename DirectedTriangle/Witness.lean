module
public import DirectedTriangle.Slices
public import DirectedTriangle.Comparison
public import DirectedTriangle.SecondPredictors
public import DirectedTriangle.SecondScore

/-! # Strict savings and a sign change for the full second score -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle.Second

open Census Predictor

/-- The first four positions give word 265. Positions 4 and 5 have no mutual arc. -/
def sample : Graph (Fin 6) where
  arc i j := (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨
    (i = 4 ∧ j = 1) ∨ (i = 5 ∧ (j = 0 ∨ j = 1))
  asymm := by decide +kernel
  triangle := by decide +kernel

theorem sample_words :
    Squares.fourIndex sample 0 1 2 3 = 265 ∧
    sample.five 0 1 2 3 4 = 265 + 4096 * 8 ∧ sample.five 0 1 2 3 5 = 265 + 4096 * 10 ∧
    idx sample 0 1 2 3 4 = 6 ∧ idx sample 0 1 2 3 5 = 8 ∧
    ¬sample.arc 4 5 ∧ ¬sample.arc 5 4 := by
  norm_num [Graph.five, sig5, Squares.fourIndex, sig4, sig3, idx, Squares.singleIndex,
    col4, Graph.digit, sample]

/-- Zero-based extra record 796 is the 62nd predictor with this root word.
The lookup uses the very same list as the second regular score. -/
def rule796 : Predictor := (predictors 265)[61]'(by decide +kernel)

theorem rule796_mem : rule796 ∈ predictors (Squares.fourIndex sample 0 1 2 3) := by
  rw [sample_words.1]
  exact List.getElem_mem _

theorem rule796_data :
    rule796.gate = .mean ∧ rule796.weight = 1116824869735869710336 ∧
    rule796.outer = [[0, 1]] ∧ (rule796.inner 6).F = [[0, 1, 4]] ∧
    (rule796.inner 8).F = [[0, 1]] ∧ rule796.coeff 6 = 21 * 123557 ∧
    rule796.coeff 8 = 21 * 81179 ∧
    rule796.test params (265 + 4096 * 8) = true ∧
    rule796.test params (265 + 4096 * 10) = true := by
  refine ⟨rfl, ?_⟩
  decide +kernel

theorem sample_predictions :
    realR (rule796.amount sample 0 1 2 3 4) = 123557 / 1000000 ∧
    realR (rule796.amount sample 0 1 2 3 5) = 81179 / 1000000 := by
  obtain ⟨_, _, _, h4, h5, _⟩ := sample_words
  obtain ⟨_, _, _, _, _, c4, c5, _⟩ := rule796_data
  norm_num [amount, h4, h5, c4, c5, realR, unitR]

/-- For this admissible sample, the sum over the two orders is strictly smaller
with the submitted rule than with the same rule using individual squares. -/
theorem strict_saving :
    paired sample 0 1 2 3 params rule796 4 5 <
      paired sample 0 1 2 3 params {rule796 with gate := .plain} 4 5 := by
  apply sub_pos.mp
  rw [paired_saving _ _ _ _ _ _ _ rule796_data.1,
    sample_predictions.1, sample_predictions.2, rule796_data.2.1]
  norm_num [scale]

/-- Even after all permutations, this single record saves strictly on the sample. -/
theorem strict_orbit :
    Law.orbit (contribution sample params rule796 265) id <
      Law.orbit (contribution sample params {rule796 with gate := .plain} 265) id :=
  orbit_lt sample params rule796 rule796_data.1 265 id sample_words.1 strict_saving

/-- Four independent sources, then two vertices joined by a forward arc. -/
def fork : Graph (Fin 6) where
  arc i j := 4 ≤ j ∧ i < j
  asymm := by decide +kernel
  triangle := by decide +kernel

theorem fork_word : level6.get 6533 = 357912576 ∧
    Matches fork id (edge (level6.get 6533)) := by
  unfold Matches fork
  decide +kernel

/-- Extra record 1101, counting from zero, in the expanded list. -/
def rule1101 : Predictor := (predictors 1344)[140]'(by decide +kernel)

theorem rule1101_data : rule1101.gate = .mean ∧
    rule1101.weight = 465231223033889163975852032 ∧
    rule1101.coeff 54 = 0 ∧ rule1101.coeff 40 = 21 * 90215 ∧ rule1101.coeff 67 = 0 := by
  refine ⟨rfl, ?_⟩
  decide +kernel

/-- Change the gate at exactly one list position. -/
def changed (w : ℕ) : List Predictor :=
  if w = 1344 then (predictors w).set 140 {rule1101 with gate := .plain}
  else predictors w

/-- The same ordinary terms, parameters and predictors except for that gate. -/
def substituted := ordinary.add (Predictor.part changed params)

private theorem substituted_correct : substituted.Correct :=
  Part.Correct.add ordinary_correct (Predictor.correct changed params)

open Census.Slices

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

private theorem original308 : checks score 308 = true ∧
    row score 308 216 = 183899464198551851175449699646053710319748342604252750848 := by
  decide +kernel

private theorem original283 : checks score 283 = true ∧
    row score 283 202 = 183899464881115197444154172315559177195180572814659956608 ∧
    row score 283 121 = 183899467748042342061801610111172078046491769921779956608 := by
  decide +kernel

private theorem changed308 : checks substituted 308 = true ∧
    row substituted 308 216 = 183899464208570662559589698825130912881868183167452750848 := by
  decide +kernel

private theorem changed283 : checks substituted 283 = true ∧
    row substituted 283 202 = 183899464881115197444154172315559177195180572814659956608 ∧
    row substituted 283 121 = 183899467748042342061801610111172078046491769921779956608 := by
  decide +kernel

private theorem six_slices {s : Part} (hs : s.Correct)
    (ha : checks s 308 = true) (hb : checks s 283 = true) :
    Law.orbit (s.score fork).tuple id =
      ((4 * row s 308 216 + row s 283 202 + row s 283 121 : ℕ) : ℝ) - 720 * rowBias := by
  have ok : every (intact 6533 s) 6 = true := by
    change (checks s 283 && (checks s 283 && (checks s 308 && (checks s 308 &&
      (checks s 308 && (checks s 308 && true)))))) = true
    rw [ha, hb]
    rfl
  rw [exact_orbit (by decide) fork_word.2 hs ok]
  have e : total (slice 6533 s) 6 = 4 * row s 308 216 + row s 283 202 + row s 283 121 := by
    let x := row s 308 216
    change 0 + x + x + x + x + row s 283 202 + row s 283 121 =
      4 * x + row s 283 202 + row s 283 121
    ring
  rw [e]

/-- Full permutation sums on representative 6533, in the original integer units. -/
theorem fork_totals :
    Law.orbit (score.score fork).tuple id =
      -75033810255278537276515684826454818742650112 ∧
    Law.orbit (substituted.score fork).tuple id =
      40000211726304718179032294563652907434057349888 := by
  rw [six_slices correct original308.1 original283.1,
    six_slices substituted_correct changed308.1 changed283.1, original308.2,
    original283.2.1, original283.2.2, changed308.2, changed283.2.1, changed283.2.2]
  norm_num [rowBias]

/-- This single substitution violates negativity of the submitted regular score. -/
theorem sign_flip : Law.orbit (score.score fork).tuple id < 0 ∧
    0 < Law.orbit (substituted.score fork).tuple id := by
  rw [fork_totals.1, fork_totals.2]
  norm_num

end DirectedTriangle.Second
