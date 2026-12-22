module
public import DirectedTriangle.Second
public import DirectedTriangle.Product

/-! # Finite orders and weighted missing pairs

For an arc relation use `integer_floor`, `short_cycle` or `missing_pairs`. See also
`affine_pairs` and `deficit_pairs`. For a bundled graph use
`Graph.integer_bound` and `missing_affine`. The corrected bounds are
`missing_deficit`, `affine_minimum` and `Graph.unit_optimized`. Import
`DirectedTriangle.Graph` alone for the basic graph and weight definitions.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

section
variable {X : Type} [Fintype X] {G : Graph X} {s : Finset X} {w : X → ℝ}

/-- A lower bound for the corrected out-weights suffices, even at zero. -/
theorem missing_diagonal {l : ℝ} (hw : Supported s w) (hl : 0 ≤ l)
    (hf : ∀ i ∈ s, l ≤ out G w i + w i / 3) :
    Density.coefficient * l^2 ≤ missing G w + (∑ i, w i ^ 2) / 3 :=
  diagonal_of_missing (fun h k f ↦ missing_full h k f) hw hl hf

/-- Take the minimum over the designated nonempty set. -/
theorem missing_minimum (G : Graph X) (hw : Supported s w) :
    Density.coefficient * (s.inf' hw.inhabited (fun i ↦ out G w i + w i / 3))^2 ≤
      missing G w + (∑ i, w i ^ 2) / 3 := by
  refine missing_diagonal hw (Finset.le_inf' _ _ ?_) (fun i hi ↦ Finset.inf'_le _ hi)
  intro i _
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j) (ind_nonneg _))
    (div_nonneg (hw.nonneg i) (by norm_num))

/-- Unit weights give the correction at the unweighted minimum outdegree. -/
theorem Graph.unit_diagonal [Nonempty X] (G : Graph X) :
    Density.coefficient * ((G.minOut : ℝ) + 1 / 3)^2 - Fintype.card X / 3 ≤
      missing G (fun _ ↦ 1) := by
  have hw : Supported Finset.univ (fun _ : X ↦ (1 : ℝ)) :=
    ⟨Finset.univ_nonempty, by simp, by simp⟩
  have hf : ∀ i ∈ Finset.univ, (G.minOut : ℝ) + 1 / 3 ≤ out G (fun _ ↦ 1) i + 1 / 3 := by
    intro i _
    have d : out G (fun _ ↦ 1) i = G.outdegree i := by
      simp [out, ind, Finset.sum_boole, outdegree]
    rw [d]
    exact add_le_add_left (Nat.cast_le.mpr (G.minOut_le i)) _
  apply sub_le_iff_le_add.mpr
  simpa using missing_diagonal hw (by positivity) hf

/-- A lower bound for the corrected out-weights suffices, even at zero. -/
theorem affine_diagonal {l : ℝ} (hw : Supported s w) (hl : 0 ≤ l)
    (hf : ∀ i ∈ s, l ≤ out G w i + w i / 3) :
    Density.affineCoefficient * l^2 ≤ missing G w + (∑ i, w i ^ 2) / 3 :=
  (missing_deficit hw hl hf).trans (add_le_add_right (deficit_le_diagonal hw hf) _)

/-- Take the minimum over the designated nonempty set. -/
theorem affine_minimum (G : Graph X) (hw : Supported s w) :
    Density.affineCoefficient * (s.inf' hw.inhabited (fun i ↦ out G w i + w i / 3))^2 ≤
      missing G w + (∑ i, w i ^ 2) / 3 := by
  refine affine_diagonal hw (Finset.le_inf' _ _ ?_) (fun i hi ↦ Finset.inf'_le _ hi)
  intro i _
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j) (ind_nonneg _))
    (div_nonneg (hw.nonneg i) (by norm_num))

/-- Unit weights give the correction at the unweighted minimum outdegree. -/
theorem Graph.unit_affine_diagonal [Nonempty X] (G : Graph X) :
    Density.affineCoefficient * ((G.minOut : ℝ) + 1 / 3)^2 - Fintype.card X / 3 ≤
      missing G (fun _ ↦ 1) := by
  have hw : Supported Finset.univ (fun _ : X ↦ (1 : ℝ)) :=
    ⟨Finset.univ_nonempty, by simp, by simp⟩
  have hf : ∀ i ∈ Finset.univ, (G.minOut : ℝ) + 1 / 3 ≤ out G (fun _ ↦ 1) i + 1 / 3 := by
    intro i _
    have d : out G (fun _ ↦ 1) i = G.outdegree i := by
      simp [out, ind, Finset.sum_boole, outdegree]
    rw [d]
    exact add_le_add_left (Nat.cast_le.mpr (G.minOut_le i)) _
  apply sub_le_iff_le_add.mpr
  simpa using affine_diagonal hw (by positivity) hf

open Density (affineCoefficient affineCoefficient_range)

/-- Every admissible shift gives a quadratic lower bound. -/
theorem Graph.unit_shift [Nonempty X] (G : Graph X) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    affineCoefficient * ((G.minOut : ℝ) + d)^2 - 3 * Fintype.card X * d^2 ≤
      missing G (fun _ ↦ 1) := by
  have hw : Supported Finset.univ (fun _ : X ↦ (1 : ℝ)) :=
    ⟨Finset.univ_nonempty, by simp, by simp⟩
  have h (i : X) : (G.minOut : ℝ) ≤ out G (fun _ ↦ 1) i := by
    have e : out G (fun _ ↦ 1) i = G.outdegree i := by
      simp [out, ind, Finset.sum_boole, outdegree]
    rw [e]
    exact Nat.cast_le.mpr (G.minOut_le i)
  have u := missing_deficit hw (by positivity : 0 ≤ (G.minOut : ℝ) + d)
    (G := G) (fun i _ ↦ add_le_add (h i) hu)
  have b : ∑ i, (max ((G.minOut : ℝ) + d - out G (fun _ ↦ 1) i) 0)^2 ≤
      Fintype.card X * d^2 := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (le_max_right _ _) ?_ _
    exact max_le (by linarith [h i]) hd
  linarith

/-- Completing the square compares every shift with the optimum. -/
theorem shift_identity (n k C d : ℝ) (hp : 0 < 3*n-C) :
    3*n*C / (3*n-C) * k^2 - (C*(k+d)^2 - 3*n*d^2) =
      ((3*n-C)*d - C*k)^2 / (3*n-C) := by
  field_simp
  ring

/-- The maximizing shift is admissible, including at order one. -/
theorem Graph.shift_range [Nonempty X] (G : Graph X) :
    let n : ℝ := Fintype.card X
    let k : ℝ := G.minOut
    let C := affineCoefficient
    0 < 3*n-C ∧ 0 ≤ C*k/(3*n-C) ∧ C*k/(3*n-C) ≤ 1/3 := by
  intro n k C
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := X)))
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hc : C < 2643/1000 := affineCoefficient_range.2.trans (by norm_num)
  have hp : 0 < 3*n-C := by linarith
  have pos : 0 < C := lt_trans (by norm_num) affineCoefficient_range.1
  have b : k ≤ (n-1)*(337499/1000000) := G.product_bound.trans
    (mul_le_mul_of_nonneg_left second_bound.le (by linarith : 0 ≤ n-1))
  refine ⟨hp, by positivity, (div_le_iff₀ hp).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_right hc.le hk]

/-- The optimized unit-weight bound. -/
theorem Graph.unit_optimized [Nonempty X] (G : Graph X) :
    let n : ℝ := Fintype.card X
    let C := affineCoefficient
    3*n*C / (3*n-C) * (G.minOut : ℝ)^2 ≤ missing G (fun _ ↦ 1) := by
  intro n C
  obtain ⟨hp, hd, hu⟩ := G.shift_range
  have h := shift_identity n G.minOut C (C*G.minOut/(3*n-C)) hp
  rw [mul_div_cancel₀ _ hp.ne', sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at h
  exact (sub_eq_zero.mp h).le.trans (G.unit_shift hd hu)

/-- The optimum dominates both endpoints, strictly at zero shift for positive k. -/
theorem Graph.unit_comparisons [Nonempty X] (G : Graph X) :
    let n : ℝ := Fintype.card X
    let k : ℝ := G.minOut
    let C := affineCoefficient
    let b := 3*n*C / (3*n-C) * k^2
    C*k^2 ≤ b ∧ C*(k+1/3)^2 - n/3 ≤ b ∧ (0 < k → C*k^2 < b) := by
  intro n k C b
  have hp : 0 < 3*n-C := G.shift_range.1
  have h (d : ℝ) : 0 ≤ b - (C*(k+d)^2 - 3*n*d^2) := by
    unfold b
    rw [shift_identity n k C d hp]
    exact div_nonneg (sq_nonneg _) hp.le
  refine ⟨by linarith [h 0], by linarith [h (1/3)], ?_⟩
  intro hk
  have hc : 0 < C := lt_trans (by norm_num) affineCoefficient_range.1
  have pos : 0 < (C*k)^2/(3*n-C) := by positivity
  have e := shift_identity n k C 0 hp
  unfold b
  simp only [mul_zero, zero_sub, neg_sq] at e
  linarith

end

variable {V : Type} [Fintype V] [Nonempty V]

/-- For a singleton use `Graph.singleton_minOut` instead. -/
theorem Graph.integer_bound (G : Graph V) (hn : 1 < Fintype.card V) :
    1000000 * G.minOut < 337499 * (Fintype.card V - 1) :=
  G.integer_of_bound second_bound hn

/-- Rounding the product bound, with the singleton included. -/
theorem Graph.rounding_bound (G : Graph V) (hs : smallOrder (Fintype.card V)) :
    G.minOut < (Fintype.card V + 2) / 3 :=
  G.rounding_of_bound second_bound hs

/-- A digon or a directed triangle at the conjectured threshold for these orders.
Use `through_83` to supply the order condition uniformly up to 83. -/
theorem short_cycle (R : V → V → Prop) (hl : ∀ i, ¬ R i i) (hs : smallOrder (Fintype.card V))
    (hf : ∀ i, (Fintype.card V + 2) / 3 ≤ (Finset.univ.filter (R i)).card) :
    (∃ i j, i ≠ j ∧ R i j ∧ R j i) ∨ ∃ i j k, R i j ∧ R j k ∧ R k i :=
  short_cycle_of_bound second_bound R hl hs hf

/-! ## Statements for an unbundled relation -/

section

variable {X : Type} [Fintype X] (A : X → X → Prop)

/-- The weighted result in terms of the arc relation and two explicit sums.
Weights on the selected set may be zero. -/
theorem missing_pairs (ha : ∀ i j, A i j → ¬ A j i)
    (ht : ∀ i j l, A i j → A j l → ¬ A l i)
    (s : Finset X) (w : X → ℝ) (k : ℝ) (hs : s.Nonempty)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, i ∉ s → w i = 0)
    (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ ∑ j, if A i j then w j else 0) :
    1321 / 500 * k^2 <
      ∑ i, w i * ∑ j, if i ≠ j ∧ ¬ A i j ∧ ¬ A j i then w j else 0 := by
  let G : Graph X := ⟨A, fun {i j} ↦ ha i j, fun {i j l} ↦ ht i j l⟩
  have h : ∀ i ∈ s, k ≤ out G w i := by
    simpa only [out, ind, G, mul_ite, mul_one, mul_zero] using hf
  refine lt_of_lt_of_eq (missing_strict ⟨hs, hw, hz⟩ hk h) ?_
  unfold missing ind
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [G, mul_ite, mul_one, mul_zero]

/-- Full coefficient and strict decimal bound with the ordered sum expanded. -/
theorem missing_pairs_full (ha : ∀ i j, A i j → ¬ A j i)
    (ht : ∀ i j l, A i j → A j l → ¬ A l i)
    (s : Finset X) (w : X → ℝ) (k : ℝ) (hs : s.Nonempty)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, i ∉ s → w i = 0)
    (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ ∑ j, if A i j then w j else 0) :
    let h := ∑ i, w i * ∑ j, if i ≠ j ∧ ¬ A i j ∧ ¬ A j i then w j else 0
    Density.coefficient * k^2 ≤ h ∧ 2642004 / 1000000 * k^2 < h := by
  let G : Graph X := ⟨A, fun {i j} ↦ ha i j, fun {i j l} ↦ ht i j l⟩
  have h : ∀ i ∈ s, k ≤ out G w i := by
    simpa only [out, ind, G, mul_ite, mul_one, mul_zero] using hf
  simpa only [missing, ind, G, mul_ite, mul_one, mul_zero] using
    And.intro (missing_full ⟨hs, hw, hz⟩ hk h) (missing_sharp ⟨hs, hw, hz⟩ hk h)

/-- Corrected floor and diagonal term with the same ordered-pair convention. -/
theorem diagonal_pairs (ha : ∀ i j, A i j → ¬ A j i)
    (ht : ∀ i j l, A i j → A j l → ¬ A l i)
    (s : Finset X) (w : X → ℝ) (l : ℝ) (hs : s.Nonempty)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, i ∉ s → w i = 0)
    (hl : 0 ≤ l) (hf : ∀ i ∈ s, l ≤ (∑ j, if A i j then w j else 0) + w i / 3) :
    Density.coefficient * l^2 ≤
      (∑ i, w i * ∑ j, if i ≠ j ∧ ¬ A i j ∧ ¬ A j i then w j else 0) + (∑ i, w i^2) / 3 := by
  let G : Graph X := ⟨A, fun {i j} ↦ ha i j, fun {i j l} ↦ ht i j l⟩
  have h : ∀ i ∈ s, l ≤ out G w i + w i / 3 := by
    simpa only [out, ind, G, mul_ite, mul_one, mul_zero] using hf
  simpa only [missing, ind, G, mul_ite, mul_one, mul_zero] using
    missing_diagonal ⟨hs, hw, hz⟩ hl h

/-- Full coefficient and strict decimal bound with the ordered sum expanded. -/
theorem affine_pairs (ha : ∀ i j, A i j → ¬ A j i)
    (ht : ∀ i j l, A i j → A j l → ¬ A l i)
    (s : Finset X) (w : X → ℝ) (k : ℝ) (hs : s.Nonempty)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, i ∉ s → w i = 0)
    (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ ∑ j, if A i j then w j else 0) :
    let h := ∑ i, w i * ∑ j, if i ≠ j ∧ ¬ A i j ∧ ¬ A j i then w j else 0
    Density.affineCoefficient * k^2 < h ∧ 2642083 / 1000000 * k^2 < h := by
  let G : Graph X := ⟨A, fun {i j} ↦ ha i j, fun {i j l} ↦ ht i j l⟩
  have h : ∀ i ∈ s, k ≤ out G w i := by
    simpa only [out, ind, G, mul_ite, mul_one, mul_zero] using hf
  simpa only [missing, ind, G, mul_ite, mul_one, mul_zero] using
    And.intro (missing_affine ⟨hs, hw, hz⟩ hk h) (missing_decimal ⟨hs, hw, hz⟩ hk h)

/-- Corrected floor and deficit charge with the same ordered-pair convention. -/
theorem deficit_pairs (ha : ∀ i j, A i j → ¬ A j i)
    (ht : ∀ i j l, A i j → A j l → ¬ A l i)
    (s : Finset X) (w : X → ℝ) (l : ℝ) (hs : s.Nonempty)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, i ∉ s → w i = 0)
    (hl : 0 ≤ l) (hf : ∀ i ∈ s, l ≤ (∑ j, if A i j then w j else 0) + w i / 3) :
    Density.affineCoefficient * l^2 ≤
      (∑ i, w i * ∑ j, if i ≠ j ∧ ¬ A i j ∧ ¬ A j i then w j else 0) +
        3 * ∑ i ∈ s, (max (l - ∑ j, if A i j then w j else 0) 0)^2 := by
  let G : Graph X := ⟨A, fun {i j} ↦ ha i j, fun {i j l} ↦ ht i j l⟩
  have h : ∀ i ∈ s, l ≤ out G w i + w i / 3 := by
    simpa only [out, ind, G, mul_ite, mul_one, mul_zero] using hf
  simpa only [out, missing, ind, G, mul_ite, mul_one, mul_zero] using
    missing_deficit ⟨hs, hw, hz⟩ hl h

/-- The integer comparison for any common lower bound on the outdegrees. -/
theorem integer_floor [Nonempty X] (ha : ∀ i j, A i j → ¬ A j i)
    (ht : ∀ i j l, A i j → A j l → ¬ A l i)
    (k : ℕ) (hf : ∀ i, k ≤ (Finset.univ.filter (A i)).card) (hn : 1 < Fintype.card X) :
    1000000 * k < 337499 * (Fintype.card X - 1) := by
  let G : Graph X := ⟨A, fun {i j} ↦ ha i j, fun {i j l} ↦ ht i j l⟩
  have h : k ≤ G.minOut := Finset.le_inf' _ _ fun i _ ↦ hf i
  exact (Nat.mul_le_mul_left _ h).trans_lt (G.integer_bound hn)

end

end DirectedTriangle
