module
public import DirectedTriangle.Multipliers

/-! # The initial missing-pair coefficient

Every tight vertex has at least 1 − d missing mass, by testing its
successors. On the reversed tight graph the multipliers then realize
that minimum out-weight.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle
variable {V : Type} [Fintype V] {G : Graph V} {x : V → ℝ} {d g : ℝ} {m : ℕ}

theorem Core.tight_gap (h : Core g G x) (hm : Minimal d m) (small : Fintype.card V < m)
    (i : V) (hi : out G x i = 1) : 1 - d < gap G x i := by
  let s := Finset.univ.filter (G.arc i)
  have eq : ∑ j ∈ s, x j = 1 := by
    simpa [s, Finset.sum_filter, out, ind] using hi
  have hs : s.card < m := lt_of_le_of_lt (Finset.card_le_univ _) small
  have hh := hm.restrict G s x hs h.nonneg (by rw [eq]; norm_num)
  push Not at hh
  obtain ⟨j, hj, hl⟩ := hh
  rw [eq, mul_one] at hl
  have a := (Finset.mem_filter.mp hj).2
  have le : out G x j ≤ (∑ k ∈ s, x k * ind (G.arc j k)) + gap G x i := by
    unfold out gap
    unfold s
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases b : G.arc i k
    · simp [ind, b]
    by_cases c : G.arc j k
    · have he : i ≠ k := by rintro rfl; exact G.asymm a c
      simp [ind, b, c, he, G.triangle a c]
    · simp only [c, b, show ind False = 0 by simp [ind], mul_zero, ite_false, zero_add]
      exact mul_nonneg (h.nonneg k) (ind_nonneg _)
  linarith [h.floor j]

theorem Core.initial [Nonempty V] (h : Core g G x) (hm : Minimal d m)
    (small : Fintype.card V < m) : 1 - d < d * g ∨ d < 0 := by
  by_cases hd : d < 0
  · exact Or.inr hd
  left
  obtain ⟨p, hp, ht, hw⟩ := h.multipliers
  let H : Graph (Tight G x) := {
    arc i j := G.arc j.val i.val
    asymm := fun ⦃_ _⦄ a ↦ G.asymm a
    triangle := fun ⦃_ _ _⦄ a b ↦ G.triangle b a }
  have hlt : Fintype.card (Tight G x) < m :=
    lt_of_le_of_lt (Fintype.card_subtype_le _) small
  have hbad := hm _ hlt
  by_contra! hn
  apply hbad
  refine ⟨Tight G x, inferInstance, rfl, H, p, hp, ht.symm ▸ h.cost_pos, ?_⟩
  intro i
  rw [ht]
  have hl := h.tight_gap hm small i i.property
  rw [← hw] at hl
  exact ((mul_le_mul_of_nonneg_left h.low (le_of_not_gt hd)).trans hn).trans hl.le


/-- Normalize a supported vector, keeping only its active indices. -/
theorem low_of_small_missing {s : Finset V} {k : ℝ} (hw : Supported s x)
    (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ out G x i)
    (hc : missing G x ≤ g * k ^ 2) : Low g s.card := by
  let y (i : V) := x i / k
  have hy (i : V) := div_nonneg (hw.nonneg i) hk.le
  refine ⟨s, inferInstance, hw.inhabited.to_subtype, Fintype.card_coe s, G.draw Subtype.val,
    fun i ↦ y i, ⟨fun i ↦ hy _, ?_⟩, (restrict_missing G hy s).trans ?_⟩
  · intro i
    unfold out
    change 1 ≤ ∑ j : s, x j / k * ind (G.arc i j)
    rw [Finset.sum_coe_sort (s := s) (f := fun j ↦ x j / k * ind (G.arc i j))]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, le_div_iff₀ hk, one_mul]
    rw [Finset.sum_subset (Finset.subset_univ s) (by
      intro j _ hj
      simp [hw.vanishes j hj])]
    exact hf _ i.property
  · have e : missing G y = missing G x / k ^ 2 := by
      unfold missing
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [y, div_mul_eq_mul_div, ← Finset.sum_div, sq]
      field_simp
    exact e.le.trans ((div_le_iff₀ (sq_pos_of_pos hk)).mpr hc)

/-- A contradiction for minimal counterexamples yields all local bounds. -/
theorem prior_of_cores (hm : Minimal d m) {α : ℝ} (ha : 0 < α)
    (exclude : ∀ (W : Type) [Fintype W] [Nonempty W] (_ : Fintype.card W < m)
      (H : Graph W) (w : W → ℝ), Core (1 / α) H w → False) : Prior V m d α where
  degree := hm.degree
  hole G s w k hs hw hf hk := by
    by_contra! hn
    have hc : missing G w ≤ 1 / α * k ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha, mul_comm]
      exact hn.le
    obtain ⟨W, fw, nw, hW, H, y, h⟩ := core_exists (low_of_small_missing hw hk hf hc)
    exact exclude W (hW.trans_lt hs) H y h

/-- The initial coefficient uses only smaller-order triangle bounds. -/
theorem initial_prior (hm : Minimal d m) (hd : 0 < d) {α : ℝ} (ha : 0 < α)
    (hs : d ≤ α * (1 - d)) : Prior V m d α := by
  apply prior_of_cores hm ha
  intro W fw nw hW H w h
  have hl := (h.initial hm hW).resolve_right (not_lt_of_ge hd.le)
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ ha] at hl
  nlinarith

end DirectedTriangle
