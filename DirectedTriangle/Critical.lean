module
public import DirectedTriangle.Transfer
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Field

/-! # Critical order

Minimize the order among feasible real-weight orientations. A smaller set
can use arbitrary nonnegative weights in either orientation. No rational
approximation or attainment of the supremum is required.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

/-- Feasible unnormalized weights at order n. -/
def Feasible (d : ℝ) (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Fintype.card V = n)
    (G : Graph V) (w : V → ℝ), (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i ∧
      ∀ i, d * (∑ j, w j) ≤ out G w i

/-- Every smaller order is excluded. -/
def Minimal (d : ℝ) (n : ℕ) : Prop := ∀ l < n, ¬ Feasible d l

variable {V : Type} [Fintype V] {d : ℝ} {m : ℕ}

omit [Fintype V] in
theorem Minimal.restrict (h : Minimal d m) (G : Graph V) (s : Finset V) (w : V → ℝ)
    (hs : s.card < m) (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i ∈ s, w i) :
    ¬ ∀ i ∈ s, d * (∑ j ∈ s, w j) ≤ ∑ j ∈ s, w j * ind (G.arc i j) := by
  intro hex
  apply h s.card hs
  refine ⟨s, inferInstance, Fintype.card_coe s, G.draw Subtype.val,
    fun i ↦ w i, fun i ↦ hw _, ?_, ?_⟩
  · rwa [← Finset.sum_attach s w] at ht
  · intro i
    have hi := hex i i.property
    rw [← Finset.sum_attach s w,
      ← Finset.sum_attach s (fun j ↦ w j * ind (G.arc i j))] at hi
    exact hi

theorem Minimal.degree (h : Minimal d m) (G : Graph V) (s : Finset V) (w : V → ℝ)
    (k : ℝ) (hs : s.card < m) (hw : Supported s w) (hf : ∀ i ∈ s, k ≤ out G w i) :
    k ≤ d * ∑ i, w i := by
  have e (f : V → ℝ) :
      ∑ i ∈ s, w i * f i = ∑ i, w i * f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hw.vanishes i hi, zero_mul]
  have e' : ∑ i ∈ s, w i = ∑ i, w i := by simpa using e (fun _ ↦ 1)
  by_cases ht : 0 < ∑ i ∈ s, w i
  · by_contra! hk
    apply h.restrict G s w hs hw.nonneg ht
    intro i hi
    rw [e', e]
    exact hk.le.trans (hf i hi)
  · have z : ∑ i, w i = 0 := le_antisymm (e' ▸ le_of_not_gt ht)
      (Finset.sum_nonneg fun i _ ↦ hw.nonneg _)
    obtain ⟨i, hi⟩ := hw.inhabited
    apply (hf i hi).trans
    rw [z, mul_zero]
    refine le_trans ?_ z.le
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : G.arc i j <;> simp [ind, hj, hw.nonneg j]

theorem Minimal.predecessor (h : Minimal d (Fintype.card V)) (hd : 0 < d)
    (G : Graph V) (p : Law V) (hf : ∀ i, d ≤ p.mass (G.arc i)) :
    ∀ x, ∃ y, G.arc y x := by
  intro x
  by_contra! hn
  let s := Finset.univ.erase x
  have hs : s.card < Fintype.card V := by
    simpa [s] using Finset.card_erase_lt_of_mem (Finset.mem_univ x)
  have he (i : V) : ∑ j ∈ s, p.weight j * ind (G.arc i j) = p.mass (G.arc i) := by
    unfold Law.mass Law.avg
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have : j = x := by simpa [s] using hj
    simp [this, ind, hn]
  have ht : 0 < ∑ i ∈ s, p.weight i := by
    refine (hd.trans_le (hf x)).trans_le ?_
    rw [← he]
    apply Finset.sum_le_sum
    intro j _
    by_cases ha : G.arc x j <;> simp [ind, ha, p.nonneg j]
  apply h.restrict G s p.weight hs p.nonneg ht
  intro i _
  rw [he]
  have hle : ∑ j ∈ s, p.weight j ≤ 1 := by
    rw [← p.total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ ↦ p.nonneg j)
  exact (mul_le_of_le_one_right hd.le hle).trans (hf i)

theorem critical (hd : 0 < d) (G : Graph V) (p : Law V) (hf : ∀ i, d ≤ p.mass (G.arc i)) :
    ∃ (W : Type) (_ : Fintype W) (H : Graph W) (μ : Law W),
      Minimal d (Fintype.card W) ∧ (∀ i, d ≤ μ.mass (H.arc i)) ∧
      (∀ i, ∃ j, H.arc j i) := by
  have hex : ∃ n, Feasible d n := by
    refine ⟨_, V, inferInstance, rfl, G, p.weight, p.nonneg, ?_, ?_⟩
    · rw [p.total]; norm_num
    · rw [p.total, mul_one]
      exact hf
  have hm : Minimal d (Nat.find hex) := fun _ h ↦ Nat.find_min hex h
  obtain ⟨W, fw, hcard, H, w, hw, ht, h⟩ := Nat.find_spec hex
  rw [← hcard] at hm
  let μ : Law W := {
    weight := fun i ↦ w i / ∑ j, w j
    nonneg := fun i ↦ div_nonneg (hw i) ht.le
    total := by rw [← Finset.sum_div, div_self ht.ne'] }
  have hf' (i : W) : d ≤ μ.mass (H.arc i) := by
    simp only [Law.mass, Law.avg, μ, div_mul_eq_mul_div, ← Finset.sum_div]
    exact (le_div_iff₀ ht).mpr (h i)
  exact ⟨W, fw, H, μ, hm, hf', hm.predecessor hd H μ hf'⟩


/-- Information available to a final regular score. -/
structure Regular (G : Graph V) (p : Law V) (d α : ℝ) : Prop where
  degree : ∀ i, p.mass (G.arc i) = d
  linear : ∀ (I : Type) (F : Upset I) (v : I → V), F.Witness v G →
    d ≤ p.mass (F.outside v G) + d * p.mass (F.inside v G)
  proper : ∀ (I : Type) (F : Upset I) (v : I → V) (i : I),
    (∀ A, F.hit A → i ∈ A) → p.Bounds G (F.inside v G) d α

theorem trimmed {α : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ha : 0 ≤ α)
    (G : Graph V) (p : Law V) (pred : ∀ i, ∃ j, G.arc j i)
    (prev : Prior V (Fintype.card V) d α) (hf : ∀ i, d ≤ p.mass (G.arc i)) :
    ∃ μ : Law (V × (V → Bool)), Regular G.trim μ d α := by
  obtain ⟨μ, he⟩ := p.regularize G hd hf
  have transfer (U : V × (V → Bool) → Prop)
      (miss : ¬ ∀ i, ∃ x, U x ∧ x.1 = i) : μ.Bounds G.trim U d α := by
    apply μ.transfer U G.trim_lift ha prev
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _, fun h ↦ miss fun i ↦ ?_⟩
    exact (Law.mem_cells _ _).mp (h (Finset.mem_univ i))
  refine ⟨μ, he, ?_, ?_⟩
  · intro I F v hw
    apply F.linear v (fun i ↦ (he i).ge) hw hd.le le_rfl hd'
    by_cases h : ∀ i, ∃ x, F.inside v G.trim x ∧ x.1 = i
    · exact Or.inr (G.trim_lift.full F v pred h)
    · exact Or.inl (transfer _ h)
  · intro I F v i common
    exact transfer _ (fun h ↦ G.trim_lift.omits_root F v common (h (v i).1))

/-- Separate the smaller-order missing-pair proof and the final score from
the minimal-support argument. Both obligations are uniform in the order. -/
theorem strict_of_regular_exclusion {α t : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hlt : d < t) (ha : 0 ≤ α)
    (holes : ∀ (W : Type) [Fintype W], Minimal d (Fintype.card W) →
      Prior W (Fintype.card W) d α)
    (exclude : ∀ (W : Type) [Fintype W] (H : Graph W) (μ : Law W),
      Regular H μ d α → False) : cStar < t := by
  apply strict_of_exclusion hlt
  intro W fw nw G hf
  obtain ⟨X, fx, H, p, hm, hp, pred⟩ := critical hd G (Law.uniform W) hf
  obtain ⟨μ, hr⟩ := trimmed hd hd' ha H p pred (holes X hm) hp
  exact exclude _ H.trim μ hr

end DirectedTriangle
