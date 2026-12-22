module
public import DirectedTriangle.Critical
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Basic

/-! # Reduction to a positive minimizer of the missing mass

Normalize to unit minimum out-weight. Capping at one gives a compact domain
without changing the optimum. At the smallest order violating a proposed
bound, every coordinate and every nonneighbor mass must be positive.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

variable {V : Type} [Fintype V]

/-- Unit out-weight feasibility. -/
structure UnitFloor (G : Graph V) (w : V → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  floor : ∀ i, 1 ≤ out G w i

/-- Total weight of distinct nonneighbors. -/
def gap (G : Graph V) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, w j * ind (i ≠ j ∧ ¬G.arc i j ∧ ¬G.arc j i)

theorem gap_nonneg (G : Graph V) {w : V → ℝ} (h : ∀ i, 0 ≤ w i) (i : V) :
    0 ≤ gap G w i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (h j) (ind_nonneg _)

theorem missing_mono (G : Graph V) {w v : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hle : ∀ i, w i ≤ v i) : missing G w ≤ missing G v := by
  apply Finset.sum_le_sum
  intro i _
  refine mul_le_mul (hle i) ?_ (gap_nonneg G hw i) ((hw i).trans (hle i))
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle j) (ind_nonneg _)

theorem UnitFloor.cap {G : Graph V} {w : V → ℝ} (h : UnitFloor G w) :
    UnitFloor G (fun i ↦ min (w i) 1) := by
  have hn (i : V) : 0 ≤ min (w i) 1 := le_min (h.nonneg i) zero_le_one
  refine ⟨hn, fun i ↦ ?_⟩
  by_cases hs : ∃ j, G.arc i j ∧ 1 ≤ w j
  · obtain ⟨j, ha, hj⟩ := hs
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun k ↦ min (w k) 1 * ind (G.arc i k))
      (fun k _ ↦ mul_nonneg (hn k) (ind_nonneg _)) (Finset.mem_univ j))
    simp [ind, ha, min_eq_right hj]
  · push Not at hs
    refine (h.floor i).trans (Finset.sum_le_sum ?_)
    intro j _
    by_cases ha : G.arc i j
    · simp [min_eq_left (hs j ha).le]
    · simp [ind, ha]

theorem minimize {G : Graph V} {w : V → ℝ} (h : UnitFloor G w) :
    ∃ x, UnitFloor G x ∧ ∀ y, UnitFloor G y → missing G x ≤ missing G y := by
  let K := Set.Icc (0 : V → ℝ) 1 ∩ ⋂ i, {x : V → ℝ | 1 ≤ out G x i}
  have compact : IsCompact K := by
    apply isCompact_Icc.inter_right
    apply isClosed_iInter
    intro i
    apply isClosed_le continuous_const
    unfold out
    fun_prop
  have mem {v : V → ℝ} (hv : UnitFloor G v) : (fun i ↦ min (v i) 1) ∈ K :=
    ⟨⟨hv.cap.nonneg, fun i ↦ min_le_right _ _⟩, Set.mem_iInter.mpr hv.cap.floor⟩
  have cont : Continuous (missing G) := by
    unfold missing
    fun_prop
  obtain ⟨x, hx, opt⟩ := compact.exists_isMinOn ⟨_, mem h⟩ cont.continuousOn
  refine ⟨x, ⟨hx.1.1, Set.mem_iInter.mp hx.2⟩, fun y hy ↦ ?_⟩
  exact (opt (mem hy)).trans (missing_mono G hy.cap.nonneg fun i ↦ min_le_left _ _)

/-- Failure at a specified order and normalized scale. -/
def Low (g : ℝ) (n : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (_ : Fintype.card W = n)
    (G : Graph W) (x : W → ℝ), UnitFloor G x ∧ missing G x ≤ g

theorem restrict_missing (G : Graph V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset V) :
    missing (G.draw (fun i : s ↦ i.val)) (fun i ↦ x i) ≤ missing G x := by
  unfold missing
  simp only [Graph.draw, ne_eq, ← Subtype.val_inj]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ s) (fun i _ _ ↦ mul_nonneg (hx i) (gap_nonneg G hx i)))
  rw [← Finset.sum_coe_sort (s := s)]
  apply Finset.sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_left ?_ (hx i)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (f := fun j ↦ x j * ind (i.val ≠ j ∧ ¬G.arc i j ∧ ¬G.arc j i))
    (fun j _ _ ↦ mul_nonneg (hx j) (ind_nonneg _)))
  rw [← Finset.sum_coe_sort (s := s)]


variable {g : ℝ} {G : Graph V} {x : V → ℝ}

/-- A core of least offending order. -/
structure Core (g : ℝ) (G : Graph V) (x : V → ℝ) : Prop extends UnitFloor G x where
  low : missing G x ≤ g
  least : ∀ n < Fintype.card V, ¬ Low g n
  opt : ∀ y, UnitFloor G y → missing G x ≤ missing G y

theorem core_exists {n : ℕ} (h : Low g n) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W)
      (_ : Fintype.card W ≤ n) (H : Graph W) (y : W → ℝ), Core g H y := by
  have hex : ∃ m, Low g m := ⟨n, h⟩
  obtain ⟨W, fw, nw, eq, H, w, hw, low⟩ := Nat.find_spec hex
  obtain ⟨y, hy, opt⟩ := minimize hw
  refine ⟨W, fw, nw, eq.le.trans (Nat.find_min' hex h), H, y, hy,
    (opt _ hw).trans low, fun m hm ↦ Nat.find_min hex (hm.trans_eq eq), opt⟩

theorem Core.no_subset (h : Core g G x) (s : Finset V) (hne : s.Nonempty)
    (hs : s.card < Fintype.card V)
    (closed : ∀ i ∈ s, ∀ j, G.arc i j → j ∉ s → x j = 0) : False := by
  apply h.least s.card hs
  refine ⟨s, inferInstance, hne.to_subtype, Fintype.card_coe _, G.draw Subtype.val,
    fun i ↦ x i, ⟨fun i ↦ h.nonneg _, ?_⟩, (restrict_missing G h.nonneg s).trans h.low⟩
  intro i
  simp only [out, Graph.draw]
  rw [Finset.sum_coe_sort (f := fun j ↦ x j * ind (G.arc i j)) (s := s)]
  refine (h.floor i).trans (le_of_eq (Finset.sum_subset (Finset.subset_univ s) ?_).symm)
  intro j _ hj
  by_cases a : G.arc i j
  · rw [closed i i.property j a hj, zero_mul]
  · simp [ind, a]

theorem Core.successor (h : Core g G x) (i : V) : ∃ j, G.arc i j := by
  by_contra! hn
  have := h.floor i
  norm_num [out, ind, hn] at this

theorem Core.positive (h : Core g G x) (i : V) : 0 < x i := by
  obtain ⟨j, hj⟩ := h.successor i
  have hne : j ≠ i := by rintro rfl; exact G.loopless _ hj
  by_contra! hl
  apply h.no_subset (Finset.univ.erase i) ⟨j, by simp [hne]⟩
    (by simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ i))
  intro _ _ k _ hk
  have : k = i := by simpa using hk
  exact this ▸ le_antisymm hl (h.nonneg i)

theorem Core.gap_pos (h : Core g G x) (i : V) : 0 < gap G x i := by
  by_contra! hn
  let s := Finset.univ.filter (G.arc i)
  obtain ⟨j, hj⟩ := h.successor i
  have hlt : s.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card ⟨Finset.subset_univ _, fun e ↦
      G.loopless i (Finset.mem_filter.mp (e (Finset.mem_univ i))).2⟩
  apply h.no_subset s ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩ hlt
  intro u hu v a hv
  have b := (Finset.mem_filter.mp hu).2
  have ne : i ≠ v := by rintro rfl; exact G.asymm b a
  have c : ¬G.arc i v := by simpa [s] using hv
  have le : x v * ind (i ≠ v ∧ ¬G.arc i v ∧ ¬G.arc v i) ≤ gap G x i :=
    Finset.single_le_sum (f := fun j ↦ x j * ind (i ≠ j ∧ ¬G.arc i j ∧ ¬G.arc j i))
      (fun k _ ↦ mul_nonneg (h.nonneg k) (ind_nonneg _)) (Finset.mem_univ v)
  simp [ind, ne, c, G.triangle b a] at le
  exact le_antisymm (le.trans hn) (h.nonneg _)

end DirectedTriangle
