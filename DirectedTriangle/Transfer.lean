module
public import DirectedTriangle.Trim

/-! # Transfer to the cells of a smaller support

Weights are indexed by the original vertex type, with zeros off the chosen
support. This avoids choosing representatives for empty or zero-mass fibers.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

variable {V W : Type} [Fintype V] [Fintype W]

/-- A nonnegative vector on a specified nonempty subset. -/
structure Supported (s : Finset V) (w : V → ℝ) : Prop where
  inhabited : s.Nonempty
  nonneg : ∀ i, 0 ≤ w i
  vanishes : ∀ i, i ∉ s → w i = 0

/-- Bounds available on every support smaller than the critical one. -/
structure Prior (V : Type) [Fintype V] (m : ℕ) (b α : ℝ) : Prop where
  degree : ∀ (G : Graph V) (s : Finset V) (w : V → ℝ) (k : ℝ),
    s.card < m → Supported s w → (∀ i ∈ s, k ≤ out G w i) → k ≤ b * ∑ i, w i
  hole : ∀ (G : Graph V) (s : Finset V) (w : V → ℝ) (k : ℝ),
    s.card < m → Supported s w → (∀ i ∈ s, k ≤ out G w i) →
    0 < k → k ^ 2 ≤ α * missing G w

namespace Law

variable (p : Law W) (π : W → V) (U : W → Prop)

/-- Cells selected by a neighborhood. -/
def cells : Finset V := (Finset.univ.filter U).image π

/-- Aggregate the selected mass in each original cell. -/
def aggregate (i : V) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ π x = i), p.weight x * ind (U x)

theorem aggregate_sum (f : V → ℝ) :
    ∑ i, p.aggregate π U i * f i = p.avg (fun x ↦ ind (U x) * f (π x)) := by
  simp only [aggregate, Finset.sum_mul, avg, ← mul_assoc]
  rw [← Finset.sum_fiberwise Finset.univ π
    (fun x ↦ p.weight x * ind (U x) * f (π x))]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

theorem aggregate_total : ∑ i, p.aggregate π U i = p.mass U := by
  simpa [mass] using p.aggregate_sum π U (fun _ ↦ 1)

omit [Fintype V] in
theorem mem_cells {i : V} : i ∈ cells π U ↔ ∃ x, U x ∧ π x = i := by
  simp [cells]

omit [Fintype V] in
theorem aggregate_supported (hne : ∃ x, U x) :
    Supported (cells π U) (p.aggregate π U) := by
  constructor
  · obtain ⟨x, hx⟩ := hne
    exact ⟨π x, (mem_cells π U).mpr ⟨x, hx, rfl⟩⟩
  · exact fun _ ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (p.nonneg x) (ind_nonneg _)
  · intro i hi
    apply Finset.sum_eq_zero
    intro x hx
    have hn : ¬ U x := fun h ↦ hi ((mem_cells π U).mpr ⟨x, h, (Finset.mem_filter.mp hx).2⟩)
    simp [ind, hn]

variable {G : Graph V} {H : Graph W} {π : W → V} (L : G.Lift H π)

include L in
theorem aggregate_floor {k : ℝ} (h : p.Floor H U k) :
    ∀ i ∈ cells π U, k ≤ out G (p.aggregate π U) i := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := (mem_cells π U).mp hi
  unfold out
  rw [aggregate_sum]
  refine (h x hx).trans (p.avg_mono ?_)
  intro y
  by_cases ha : U y ∧ H.arc x y
  · simp [ind, ha.1, ha.2, L.restore ha.2]
  · rw [show ind (U y ∧ H.arc x y) = 0 by simp [ind, ha]]
    exact mul_nonneg (ind_nonneg _) (ind_nonneg _)

include L in
theorem aggregate_missing : missing G (p.aggregate π U) ≤ p.holes H U := by
  unfold missing
  rw [aggregate_sum]
  apply p.avg_mono
  intro x
  rw [aggregate_sum, ← avg_mul]
  apply p.avg_mono
  intro y
  by_cases h : U x ∧ U y ∧ π x ≠ π y ∧ ¬G.arc (π x) (π y) ∧ ¬G.arc (π y) (π x)
  · obtain ⟨hx, hy, hn, ha, hb⟩ := h
    have a : ¬H.arc x y := fun e ↦ ha (L.restore e)
    have b : ¬H.arc y x := fun e ↦ hb (L.restore e)
    simp [ind, hx, hy, hn, ha, hb, a, b]
  · have hz : ind (U x) * (ind (U y) *
        ind (π x ≠ π y ∧ ¬G.arc (π x) (π y) ∧ ¬G.arc (π y) (π x))) = 0 := by
      by_cases hx : U x <;> by_cases hy : U y <;> simp_all [ind]
    rw [hz]
    exact ind_nonneg _

include L in
/-- Restoring arcs improves degrees and only decreases missing mass. -/
theorem transfer {m : ℕ} {b α : ℝ} (ha : 0 ≤ α) (prev : Prior V m b α)
    (small : (cells π U).card < m) : p.Bounds H U b α where
  degree k hne h := by
    rw [← p.aggregate_total π U]
    exact prev.degree G _ _ k small (p.aggregate_supported π U hne) (p.aggregate_floor U L h)
  hole k hk hne h :=
    (prev.hole G _ _ k small (p.aggregate_supported π U hne) (p.aggregate_floor U L h) hk).trans
      (mul_le_mul_of_nonneg_left (p.aggregate_missing U L) ha)

end Law
end DirectedTriangle
