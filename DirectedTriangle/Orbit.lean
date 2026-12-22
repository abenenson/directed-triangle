module
public import DirectedTriangle.Six
public import Mathlib.Algebra.BigOperators.Fin

/-! # Permutation sums by successive deletion

For each possible last draw one may independently choose the order of
the remaining draws. This lets many different orders reuse the same
prefix calculation, while retaining the full permutation sum.
-/

@[expose] public section
noncomputable section
namespace DirectedTriangle.Law

open Equiv
variable {V : Type} {n : ℕ}

/-- Act on all but the last position. -/
def keepLast (σ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  (finSuccEquiv' (Fin.last n)).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' (Fin.last n)).symm)

@[simp] theorem keepLast_last (σ : Perm (Fin n)) :
    keepLast σ (Fin.last n) = Fin.last n := by simp [keepLast]

@[simp] theorem keepLast_cast (σ : Perm (Fin n)) (i : Fin n) :
    keepLast σ i.castSucc = (σ i).castSucc := by
  simp [keepLast, finSuccEquiv'_below, Fin.castSucc_lt_last]

theorem by_last (ρ : Fin (n + 1) → Perm (Fin (n + 1)))
    (hρ : ∀ i, ρ i (Fin.last n) = i) :
    Function.Bijective (fun q : Fin (n + 1) × Perm (Fin n) ↦ (keepLast q.2).trans (ρ q.1)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i, σ⟩ ⟨j, τ⟩ he
    have hi := Equiv.congr_fun he (Fin.last n)
    simp only [trans_apply, keepLast_last, hρ] at hi
    subst j
    have eq : σ = τ := by
      apply Equiv.ext
      intro k
      have hk := Equiv.congr_fun he k.castSucc
      simpa using hk
    rw [eq]
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- Group a full permutation sum by the final position. No stabilizer
factor or uniqueness of the prefix ordering is required. -/
theorem orbit_last (f : (Fin (n + 1) → V) → ℝ) (v : Fin (n + 1) → V)
    (ρ : Fin (n + 1) → Perm (Fin (n + 1))) (hρ : ∀ i, ρ i (Fin.last n) = i) :
    orbit f v = ∑ i, orbit (fun u : Fin n → V ↦ f (Fin.snoc u (v i)))
      (fun j ↦ v (ρ i j.castSucc)) := by
  unfold orbit
  rw [← (by_last ρ hρ).sum_comp (fun σ ↦ f (v ∘ σ)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  funext k
  cases k using Fin.lastCases <;> simp [hρ]

variable [Fintype V] (p : Law V)

/-- Split off one independent draw. -/
theorem iid_snoc (f : (Fin (n + 1) → V) → ℝ) :
    (p.iid (Fin (n + 1))).avg f =
      (p.iid (Fin n)).avg fun u ↦ p.avg fun x ↦ f (Fin.snoc u x) := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ V))
    (fun v ↦ (p.iid (Fin (n + 1))).weight v * f v), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [iid, Fin.prod_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last,
    Finset.mul_sum, mul_assoc]

end DirectedTriangle.Law
