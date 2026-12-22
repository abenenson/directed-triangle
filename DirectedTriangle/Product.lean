module
public import DirectedTriangle.Graph
public import DirectedTriangle.Ceiling
public import DirectedTriangle.Chain
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Prod

/-! # Bondy's product and finite-order consequences

`Graph.product_bound` saves one vertex in the degree comparison.
`diagonal_of_missing` lifts any uniform weighted coefficient through four-cycle substitution.
`residue_cutoffs` locates the last order in each class forced by the comparison.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

variable {V W : Type}

namespace Graph

/-- Bondy's lexicographic product. Each vertex is replaced by a copy of H. -/
def lex (G : Graph V) (H : Graph W) : Graph (V × W) where
  arc x y := G.arc x.1 y.1 ∨ x.1 = y.1 ∧ H.arc x.2 y.2
  asymm := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (h | ⟨e, h⟩) (g | ⟨f, g⟩)
    · exact G.asymm h g
    · change j = i at f
      subst j
      exact G.loopless i h
    · change i = j at e
      subst j
      exact G.loopless i g
    · exact H.asymm h g
  triangle := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ a b c
    simp only at a b c
    rcases a with a | ⟨rfl, a⟩ <;> rcases b with b | ⟨rfl, b⟩ <;>
      rcases c with c | ⟨e, c⟩
    · exact G.triangle a b c
    · subst k
      exact G.asymm a b
    · exact G.asymm a c
    · subst j
      exact G.loopless i a
    · exact G.asymm b c
    · subst k
      exact G.loopless i b
    · exact G.loopless i c
    · exact H.triangle a b c

variable [Fintype V] [Fintype W] (G : Graph V) (H : Graph W)

/-- Number of successors of i. -/
def outdegree (i : V) : ℕ := (Finset.univ.filter (G.arc i)).card

/-- Unweighted minimum outdegree. -/
def minOut [Nonempty V] : ℕ := Finset.univ.inf' Finset.univ_nonempty G.outdegree

theorem minOut_le [Nonempty V] (i : V) : G.minOut ≤ G.outdegree i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem lex_outdegree (i : V) (x : W) :
    (G.lex H).outdegree (i, x) = G.outdegree i * Fintype.card W + H.outdegree x := by
  have count (j : V) (y : W) :
      (if (G.lex H).arc (i, x) (j, y) then 1 else 0 : ℕ) =
        (if G.arc i j then 1 else 0) + if j = i then (if H.arc x y then 1 else 0) else 0 := by
    by_cases e : j = i
    · subst j
      simp [lex, G.loopless]
    · simp [lex, e, Ne.symm e]
  simp only [outdegree, Finset.card_filter, Fintype.sum_prod_type, count,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset V))]
  simp [mul_comm]

variable [Nonempty V] [Nonempty W]

theorem lex_minOut :
    (G.lex H).minOut = G.minOut * Fintype.card W + H.minOut := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty G.outdegree
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty H.outdegree
    have h := (G.lex H).minOut_le (i, x)
    rw [lex_outdegree, ← hi, ← hx] at h
    exact h
  · apply Finset.le_inf'
    rintro ⟨i, x⟩ _
    rw [lex_outdegree]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (G.minOut_le i)) (H.minOut_le x)

/-- Minimum ratio under substitution, with no asymptotic error. -/
theorem ratio_lex :
    ratio (G.lex H) = (G.minOut + ratio H) / Fintype.card V := by
  change ((G.lex H).minOut : ℝ) / _ = ((G.minOut : ℝ) + H.minOut / (Fintype.card W : ℝ)) / _
  rw [lex_minOut, Fintype.card_prod]
  push_cast
  field_simp

theorem ratio_le_one : ratio G ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card V)).mpr
  rw [one_mul]
  exact Nat.cast_le.mpr ((G.minOut_le i).trans
    ((Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)))

theorem ratio_le_cStar : ratio G ≤ cStar := by
  refine le_csSup ⟨1, ?_⟩ ⟨V, inferInstance, inferInstance, G, rfl⟩
  rintro r ⟨X, fx, nx, K, rfl⟩
  exact K.ratio_le_one

/-- Take the supremum in the graph substituted at each vertex. -/
theorem product_bound : (G.minOut : ℝ) ≤ (Fintype.card V - 1 : ℝ) * cStar := by
  have h : cStar ≤ cStar * Fintype.card V - G.minOut := by
    apply csSup_le ratios_nonempty
    rintro r ⟨X, fx, nx, K, rfl⟩
    have b := (G.lex K).ratio_le_cStar
    rw [ratio_lex, div_le_iff₀ (by positivity)] at b
    linarith
  linarith

theorem singleton_minOut (h : Fintype.card V = 1) : G.minOut = 0 := by
  have b := G.product_bound
  rw [h] at b
  simpa using b

/-- The premise is supplied by the two-stage supremum bound. -/
theorem integer_of_bound (h : cStar < 337499 / 1000000) (hn : 1 < Fintype.card V) :
    1000000 * G.minOut < 337499 * (Fintype.card V - 1) := by
  have hp : (0 : ℝ) < Fintype.card V - 1 := sub_pos.mpr (by exact_mod_cast hn)
  have b := G.product_bound.trans_lt (mul_lt_mul_of_pos_left h hp)
  have r : (1000000 : ℝ) * G.minOut < 337499 * (↑(Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn.le]
    push_cast
    linarith
  exact_mod_cast r

end Graph

/-- Orders at which the integer comparison forces a degree below one third. -/
def smallOrder (n : ℕ) : Prop :=
  (n % 3 = 0 ∧ n ≤ 81) ∨ (n % 3 = 1 ∧ n ≤ 241) ∨ (n % 3 = 2 ∧ n ≤ 161)

theorem residue_cutoffs (n : ℕ) :
    337499 * (n - 1) ≤ 1000000 * ((n + 2) / 3) ↔ smallOrder n := by
  unfold smallOrder
  omega

theorem through_83 {n : ℕ} (h : n ≤ 83) : smallOrder n := by
  unfold smallOrder
  omega

section
variable [Fintype V] [Nonempty V]

theorem Graph.rounding_of_bound (G : Graph V) (h : cStar < 337499 / 1000000)
    (hs : smallOrder (Fintype.card V)) : G.minOut < (Fintype.card V + 2) / 3 := by
  have hn := Fintype.card_pos (α := V)
  by_cases h1 : Fintype.card V = 1
  · rw [G.singleton_minOut h1, h1]
    decide
  exact Nat.lt_of_mul_lt_mul_left
    ((G.integer_of_bound h (by omega)).trans_le ((residue_cutoffs _).mpr hs))

/-- The digon alternative allows the input to have opposite arcs. -/
theorem short_cycle_of_bound (h : cStar < 337499 / 1000000)
    (R : V → V → Prop) (hl : ∀ i, ¬ R i i) (hs : smallOrder (Fintype.card V))
    (hf : ∀ i, (Fintype.card V + 2) / 3 ≤ (Finset.univ.filter (R i)).card) :
    (∃ i j, i ≠ j ∧ R i j ∧ R j i) ∨ ∃ i j k, R i j ∧ R j k ∧ R k i := by
  by_contra hc
  let G : Graph V := ⟨R, fun {i j} a b ↦ hc (.inl ⟨i, j, fun e ↦ hl i (e ▸ a), a, b⟩),
    fun {i j k} a b c ↦ hc (.inr ⟨i, j, k, a, b, c⟩)⟩
  exact (G.rounding_of_bound h hs).not_ge (Finset.le_inf' _ _ fun i _ ↦ hf i)

end

/-- The directed cycle used to split every atom into four equal copies. -/
def fourCycle : Graph (Fin 4) where
  arc i j := i + 1 = j
  asymm := by decide +kernel
  triangle := by decide +kernel

/-- Uniform weights on each four-vertex fiber. -/
def quarters (w : V → ℝ) (x : V × Fin 4) := w x.1 / 4

section
variable [Fintype V] (G : Graph V) (w : V → ℝ)

/-- Internal edges add exactly one copy to the out-weight. -/
theorem out_quarters (i : V) (x : Fin 4) :
    out (G.lex fourCycle) (quarters w) (i, x) = out G w i + w i / 4 := by
  have e (j : V) :
      ∑ y, quarters w (j,y) * ind ((G.lex fourCycle).arc (i,x) (j,y)) =
        w j * ind (G.arc i j) + if i = j then w j / 4 else 0 := by
    by_cases h : i = j
    · subst j
      simp [quarters, Graph.lex, fourCycle, G.loopless, ind]
    · simp [quarters, Graph.lex, h]
      ring
  simp only [out, Fintype.sum_prod_type, e, Finset.sum_add_distrib]
  simp

private theorem sum_quarters (f : V → ℝ) :
    ∑ x, quarters w x * f x.1 = ∑ i, w i * f i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [quarters]
  ring

/-- The new missing pairs consume exactly the decrease in the diagonal term. -/
theorem quarters_identity :
    missing (G.lex fourCycle) (quarters w) + (∑ x, quarters w x ^ 2) / 3 =
      missing G w + (∑ i, w i ^ 2) / 3 := by
  have h := account (G.lex fourCycle) (quarters w)
  have ht : ∑ x, quarters w x = ∑ i, w i := by
    simpa using sum_quarters w (fun _ ↦ 1)
  have hd : ∑ x, quarters w x * quarters w x = (∑ i, w i ^ 2) / 4 := by
    rw [Finset.sum_div]
    simpa [quarters, sq, ← mul_div_assoc] using sum_quarters w (fun i ↦ w i / 4)
  have ha : arcMass (G.lex fourCycle) (quarters w) =
      arcMass G w + ∑ x, quarters w x * quarters w x := by
    have e (x : V × Fin 4) :
        out (G.lex fourCycle) (quarters w) x = out G w x.1 + quarters w x :=
      out_quarters G w x.1 x.2
    simp only [arcMass, e, mul_add, Finset.sum_add_distrib, sum_quarters]
  rw [ht, account G w, ha, hd] at h
  simp only [sq] at hd h ⊢
  linarith

end

section

variable {c : ℝ}
variable (bound : ∀ {U : Type} [Fintype U] {H : Graph U} {t : Finset U} {v : U → ℝ} {k : ℝ},
  Supported t v → 0 < k → (∀ i ∈ t, k ≤ out H v i) → c * k^2 ≤ missing H v)

include bound

/-- Each substitution preserves both corrected quantities and quarters the atom cap. -/
private theorem iterate_quarters (j : ℕ) :
    ∀ {U : Type} [Fintype U] {H : Graph U} {t : Finset U} {v : U → ℝ} {b l : ℝ},
    Supported t v → (∀ i, v i ≤ b) → (∀ i ∈ t, l ≤ out H v i + v i / 3) →
    0 < l - b * (1/4)^j / 3 →
    c * (l - b * (1/4)^j / 3)^2 ≤ missing H v + (∑ i, v i ^ 2) / 3 := by
  induction j with
  | zero =>
    intro U fu H t v b l hw hb hf hp
    refine (bound hw hp (H := H) ?_).trans (le_add_of_nonneg_right (by positivity))
    intro i hi
    rw [pow_zero]
    linarith [hb i, hf i hi]
  | succ j ih =>
    intro U fu H t v b l hw hb hf hp
    let r := t ×ˢ (Finset.univ : Finset (Fin 4))
    have hq : Supported r (quarters v) := by
      refine ⟨hw.inhabited.product Finset.univ_nonempty, fun x ↦
        div_nonneg (hw.nonneg _) (by norm_num), ?_⟩
      rintro ⟨i,x⟩ h
      simp [r] at h
      simp [quarters, hw.vanishes i h]
    have cap (x : U × Fin 4) : quarters v x ≤ b / 4 :=
      div_le_div_of_nonneg_right (hb _) (by norm_num)
    have floor : ∀ x ∈ r, l ≤ out (H.lex fourCycle) (quarters v) x + quarters v x / 3 := by
      rintro ⟨i,x⟩ h
      rw [out_quarters]
      change _ ≤ _ + v i / 4 / 3
      linarith [hf i (Finset.mem_product.mp h).1]
    have e : b * (1/4)^(j+1) = b / 4 * (1/4)^j := by rw [pow_succ]; ring
    rw [e] at hp ⊢
    rw [← quarters_identity H v]
    exact ih hq cap floor hp

open Filter Topology

/-- Any uniform weighted missing-pair inequality lifts to the corrected floor. -/
theorem diagonal_of_missing [Fintype V] {G : Graph V} {s : Finset V} {w : V → ℝ} {l : ℝ}
    (hw : Supported s w) (hl : 0 ≤ l) (hf : ∀ i ∈ s, l ≤ out G w i + w i / 3) :
    c * l^2 ≤ missing G w + (∑ i, w i ^ 2) / 3 := by
  rcases hl.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw.nonneg _) (gap_nonneg G hw.nonneg i)) (by positivity)
  let b := ∑ i, w i
  have hb (i : V) : w i ≤ b :=
    Finset.single_le_sum (f := w) (fun j _ ↦ hw.nonneg j) (Finset.mem_univ i)
  have ht : Tendsto (fun j : ℕ ↦ l - b * (1/4)^j / 3) atTop (𝓝 l) := by
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    simpa using (tendsto_const_nhds (x := l)).sub ((hz.const_mul b).div_const 3)
  apply le_of_tendsto ((ht.pow 2).const_mul c)
  filter_upwards [ht.eventually (lt_mem_nhds h)] with j hj
  exact iterate_quarters bound j hw hb hf hj

end

section
variable [Fintype V] (w r : V → ℝ) (L : ℕ) [NeZero L]

/-- Keep the reserve r in the last copy of each cell. -/
private def splitWeight (x : V × Fin (L+1)) : ℝ :=
  if x.2 = Fin.last L then r x.1 else (w x.1 - r x.1) / L

omit [Fintype V] in
private theorem split_total (i : V) : ∑ j, splitWeight w r L (i,j) = w i := by
  rw [Fin.sum_univ_castSucc]
  simp [splitWeight, Fin.castSucc_ne_last]
  rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne L : (L:ℝ) ≠ 0)]
  ring

omit [NeZero L] in
private theorem split_squares :
    ∑ x, splitWeight w r L x ^ 2 = (∑ i, r i ^ 2) + (∑ i, (w i - r i)^2) / L := by
  rw [Fintype.sum_prod_type, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp [splitWeight, Fin.castSucc_ne_last]
  field_simp
  ring

variable (G : Graph V)

private theorem split_missing :
    missing (G.chain (L+1)) (splitWeight w r L) = missing G w := by
  have e (i j : V) (a b : Fin (L+1)) :
      ((i,a) ≠ (j,b) ∧ ¬(G.chain (L+1)).arc (i,a) (j,b) ∧
        ¬(G.chain (L+1)).arc (j,b) (i,a)) ↔ (i ≠ j ∧ ¬G.arc i j ∧ ¬G.arc j i) := by
    by_cases h : i = j
    · subst j
      rcases lt_trichotomy a b with h | h | h <;> simp [Graph.chain, h]
    · simp [Graph.chain, h, Ne.symm h]
  simp only [missing, Fintype.sum_prod_type, e, ← Finset.sum_mul, split_total]

private theorem split_out (i : V) (a : Fin (L+1)) :
    out (G.chain (L+1)) (splitWeight w r L) (i,a) =
      out G w i + ∑ b, splitWeight w r L (i,b) * ind (a < b) := by
  have e (j : V) (b : Fin (L+1)) :
      ind ((G.chain (L+1)).arc (i,a) (j,b)) =
        ind (G.arc i j) + if i = j then ind (a < b) else 0 := by
    by_cases h : i = j
    · subst j
      simp [Graph.chain, G.loopless, ind]
    · simp [Graph.chain, h]
  simp only [out, Fintype.sum_prod_type, e, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, split_total, mul_ite, mul_zero]
  simp [Finset.sum_ite_irrel]

end

section
variable {c : ℝ}
variable (bound : ∀ {U : Type} [Fintype U] {H : Graph U} {t : Finset U} {v : U → ℝ} {k : ℝ},
  Supported t v → 0 < k → (∀ i ∈ t, k ≤ out H v i) → c * k^2 ≤ missing H v)
variable [Fintype V] {G : Graph V} {s : Finset V} {w : V → ℝ} {l : ℝ}

include bound
open Filter Topology

/-- The reserve alone pays the diagonal cost in the long-chain limit. -/
theorem reserve_of_missing (hw : Supported s w) (hl : 0 ≤ l) {r : V → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ w i)
    (hf : ∀ i ∈ s, l ≤ out G w i + r i / 3) :
    c * l^2 ≤ missing G w + (∑ i, r i^2) / 3 := by
  have lim : Tendsto (fun L : ℕ ↦ missing G w +
      ((∑ i, r i^2) + (∑ i, (w i - r i)^2) / (L : ℝ)) / 3) atTop
      (𝓝 (missing G w + (∑ i, r i^2) / 3)) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul (∑ i, (w i - r i)^2)
    simpa [div_eq_mul_inv] using
      (((h.const_add (∑ i, r i^2)).div_const 3).const_add (missing G w))
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with L hL
  let : NeZero L := ⟨hL.ne'⟩
  let t := s ×ˢ (Finset.univ : Finset (Fin (L+1)))
  have hn (x) : 0 ≤ splitWeight w r L x := by
    unfold splitWeight
    split
    · exact hr _
    · exact div_nonneg (sub_nonneg.mpr (hu _)) (by positivity)
  have hs : Supported t (splitWeight w r L) := by
    refine ⟨hw.inhabited.product Finset.univ_nonempty, hn, ?_⟩
    rintro ⟨i,a⟩ hi
    simp [t] at hi
    have hz := hw.vanishes i hi
    have e : r i = 0 := le_antisymm ((hu i).trans_eq hz) (hr i)
    simp [splitWeight, hz, e]
  rw [← split_squares, ← split_missing w r L G]
  refine diagonal_of_missing bound hs hl ?_
  rintro ⟨i,a⟩ hi
  rw [split_out]
  have floor := hf i (Finset.mem_product.mp hi).1
  have pos (b) (_ : b ∈ Finset.univ) :
      0 ≤ splitWeight w r L (i,b) * ind (a < b) := mul_nonneg (hn _) (ind_nonneg _)
  by_cases h : a = Fin.last L
  · have e : splitWeight w r L (i,a) = r i := by simp [splitWeight, h]
    rw [e]
    linarith [Finset.sum_nonneg pos]
  · have ha := lt_of_le_of_ne (Fin.le_last a) h
    have large := Finset.single_le_sum pos (Finset.mem_univ (Fin.last L))
    rw [show splitWeight w r L (i, Fin.last L) = r i by simp [splitWeight],
      show ind (a < Fin.last L) = 1 by simp [ind, ha]] at large
    linarith [hr i, hn (i,a)]

/-- It suffices to reserve three times each positive deficit. -/
theorem deficit_of_missing (hw : Supported s w) (hl : 0 ≤ l)
    (hf : ∀ i ∈ s, l ≤ out G w i + w i / 3) :
    c * l^2 ≤ missing G w + 3 * ∑ i ∈ s, (max (l - out G w i) 0)^2 := by
  let r := fun i ↦ if i ∈ s then 3 * max (l - out G w i) 0 else 0
  have hr (i) : 0 ≤ r i := by unfold r; split <;> positivity
  have hu (i) : r i ≤ w i := by
    unfold r
    split
    next h =>
      rcases le_total (l - out G w i) 0 with he | he
      · rw [max_eq_right he, mul_zero]
        exact hw.nonneg i
      · rw [max_eq_left he]
        linarith [hf i h]
    next => exact hw.nonneg i
  have e : (∑ i, r i^2) = 9 * ∑ i ∈ s, (max (l - out G w i) 0)^2 := by
    simp [r, ite_pow, mul_pow, ← Finset.mul_sum]
    norm_num
  have h := reserve_of_missing (G := G) bound hw hl hr hu (by
    intro i hi
    simp only [r, hi, ite_true]
    linarith [le_max_left (l - out G w i) 0])
  rw [e] at h
  linarith

/-- No positive universal coefficient can be attained at finite positive floor. -/
theorem strict_of_missing (hc : 0 < c) (hw : Supported s w) {k : ℝ} (hk : 0 < k)
    (hf : ∀ i ∈ s, k ≤ out G w i) : c * k^2 < missing G w := by
  let t := s.filter fun i ↦ 0 < w i
  have hz (i) (hi : i ∉ t) : w i = 0 := by
    by_cases h : i ∈ s
    · exact le_antisymm (le_of_not_gt fun h' ↦ hi (Finset.mem_filter.mpr ⟨h,h'⟩)) (hw.nonneg i)
    · exact hw.vanishes i h
  have ht : t.Nonempty := by
    by_contra h
    have e : ∀ i, w i = 0 := fun i ↦ hz i (fun hi ↦ h ⟨i,hi⟩)
    obtain ⟨i,hi⟩ := hw.inhabited
    have bad := hf i hi
    simp [out, e] at bad
    exact hk.not_ge bad
  have hn : 0 < (t.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  have ha : 0 < t.inf' ht w :=
    (Finset.lt_inf'_iff _).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  let ε := min (t.inf' ht w / 3) (c*k / (3*t.card))
  have ep : 0 < ε := lt_min (by positivity) (by positivity)
  have ec : ε * (3*t.card) ≤ c*k := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have floor (i) (hi : i ∈ t) := hf i (Finset.mem_filter.mp hi).1
  have hf' (i) (hi : i ∈ t) : k + ε ≤ out G w i + w i / 3 :=
    add_le_add (floor i hi) ((min_le_left _ _).trans
      (div_le_div_of_nonneg_right (Finset.inf'_le _ hi) (by norm_num)))
  have u := deficit_of_missing bound (show Supported t w from ⟨ht, hw.nonneg, hz⟩)
    (by positivity : 0 ≤ k + ε) hf'
  have b : ∑ i ∈ t, (max (k + ε - out G w i) 0)^2 ≤ (t.card : ℝ) * ε^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (le_max_right _ _) ?_ _
    exact max_le (by linarith [floor i hi]) ep.le
  linarith [mul_le_mul_of_nonneg_right ec ep.le, mul_pos (mul_pos hc hk) ep,
    mul_nonneg hc.le (sq_nonneg ε)]

end

/-- At every admissible floor the deficit charge is bounded by the old diagonal. -/
theorem deficit_le_diagonal [Fintype V] {G : Graph V} {s : Finset V} {w : V → ℝ} {l : ℝ}
    (hw : Supported s w) (hf : ∀ i ∈ s, l ≤ out G w i + w i / 3) :
    3 * ∑ i ∈ s, (max (l - out G w i) 0)^2 ≤ (∑ i, w i^2) / 3 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ ↦ sq_nonneg (w i))) (by norm_num : (0:ℝ) ≤ 3))
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have b : max (l - out G w i) 0 ≤ w i / 3 :=
    max_le (by linarith [hf i hi]) (div_nonneg (hw.nonneg i) (by norm_num))
  linarith [pow_le_pow_left₀ (le_max_right _ _) b 2]

end DirectedTriangle
