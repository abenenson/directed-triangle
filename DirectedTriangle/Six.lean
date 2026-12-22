module
public import DirectedTriangle.Prefix
public import DirectedTriangle.Local
public import Mathlib.Data.Fintype.Perm

/-! # Six independent draws with replacement

A conditional square uses two independent blocks with the same distribution.
Negative orbit sums contradict nonnegative expectation, including on tuples
with repeated entries.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle.Law
variable {V I W : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype W]

variable (p : Law V)

/-- Product distribution on a tuple indexed by a finite label type. -/
def iid (ι : Type) [Fintype ι] [DecidableEq ι] : Law (ι → V) where
  weight x := ∏ i, p.weight (x i)
  nonneg x := Finset.prod_nonneg fun i _ ↦ p.nonneg (x i)
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : ι ↦ V) (fun _ ↦ p.weight)]
    simp [p.total]

/-- Reordering the labels does not change the expectation. -/
theorem exchange (σ : Equiv.Perm I) (f : (I → V) → ℝ) :
    (p.iid I).avg (fun x ↦ f (x ∘ σ)) = (p.iid I).avg f := by
  let e : Equiv.Perm (I → V) :=
    ⟨fun x ↦ x ∘ σ, fun x ↦ x ∘ σ.symm, by intro x; ext; simp, by intro x; ext; simp⟩
  unfold avg
  rw [← Equiv.sum_comp e (fun x ↦ (p.iid I).weight x * f x)]
  apply Finset.sum_congr rfl
  intro x _
  have h : (p.iid I).weight (e x) = (p.iid I).weight x :=
    Equiv.prod_comp σ (fun i ↦ p.weight (x i))
  rw [h]
  rfl

theorem avg_sum (f : W → V → ℝ) :
    p.avg (fun x ↦ ∑ i, f i x) = ∑ i, p.avg (f i) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_negative {f : V → ℝ} (h : ∀ x, f x < 0) : p.avg f < 0 := by
  have hex : ∃ x, 0 < p.weight x := by
    by_contra! hn
    have : ∑ x, p.weight x ≤ 0 := Finset.sum_nonpos fun x _ ↦ hn x
    rw [p.total] at this
    norm_num at this
  obtain ⟨x, hx⟩ := hex
  exact Finset.sum_neg' (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (p.nonneg i) (h i).le)
    ⟨x, Finset.mem_univ x, mul_neg_of_pos_of_neg hx (h x)⟩

/-- The two free blocks are independent after the roots have been fixed. -/
theorem square (f : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ p.avg (fun x ↦ p.avg fun y ↦ c * (f x * f y)) := by
  simp only [avg_mul]
  have e : p.avg (fun x ↦ f x * p.avg f) = p.avg f * p.avg f := by
    simp only [avg, ← mul_assoc, Finset.sum_mul]
  rw [e]
  exact mul_nonneg hc (mul_self_nonneg _)

/-- Orbit sum over all permutations, with automorphism multiplicities. -/
def orbit (f : (I → V) → ℝ) (v : I → V) : ℝ :=
  ∑ σ : Equiv.Perm I, f (v ∘ σ)

omit [Fintype V] in
theorem orbit_perm (f : (I → V) → ℝ) (v : I → V) (τ : Equiv.Perm I) :
    orbit f (v ∘ τ) = orbit f v := by
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ f (v ∘ σ))

/-- Six-slot contradiction. Coverage need only give a representative for each tuple. -/
theorem exclude (G : Graph V) (table : Census.Table) (cover : Census.Covers G table 6)
    (f : (Fin 6 → V) → ℝ)
    (score : ∀ k < table.size, ∀ v : Fin 6 → V,
      (∀ i j : Fin 6, Census.edge (table.get k) i j = true ↔ G.arc (v i) (v j)) → orbit f v < 0)
    (h : 0 ≤ (p.iid (Fin 6)).avg f) : False := by
  have neg : (p.iid (Fin 6)).avg (orbit f) < 0 := by
    apply avg_negative
    intro v
    obtain ⟨i, hi, σ, hv⟩ := cover v
    rw [← orbit_perm f v σ]
    exact score i hi _ hv
  apply (not_lt_of_ge _ neg)
  unfold orbit
  rw [avg_sum]
  exact Finset.sum_nonneg fun σ _ ↦ by rw [exchange]; exact h

end DirectedTriangle.Law
