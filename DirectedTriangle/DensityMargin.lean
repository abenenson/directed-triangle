module
public import DirectedTriangle.DensityTerminal

/-! # From terminal density slack to a six-draw expectation bound -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle.Census

variable {V : Type} {G : Graph V} {f : (Fin 6 → V) → ℝ}

/-- Debit the margin once after summing all six ways of fixing the last position. -/
theorem density_orbit (hb : Majorizes G f (2^190) DensityUpper)
    {k : ℕ} (hk : k < level6.size) {v : Fin 6 → V} (hv : Matches G v (edge (level6.get k))) :
    Law.orbit f v ≤ -(densityMargin : ℝ) := by
  have H (i : Fin 6) := peel_sound (n := 5) (l := i) hv (maps5 k hk i i.isLt)
  choose σ he using fun i ↦ (H i).2.2
  rw [Law.orbit_last f v σ (fun i ↦ (he i).1)]
  refine le_trans (Finset.sum_le_sum
    (g := fun i : Fin 6 ↦ (DensityUpper (parent (del5 k i)) (columnId (del5 k i)) : ℝ) -
      ((2^190 : ℕ) : ℝ)) (fun i _ ↦ ?_)) ?_
  · have le := hb _ (H i).1 _ (H i).2.1 _ (he i).2.2
    simp only [Function.comp_apply, (he i).1] at le
    exact le
  · have ht := Nat.cast_le (α := ℝ) |>.mpr (density_slack k hk)
    unfold densityTotal at ht
    rw [Nat.cast_add, total_cast, Nat.cast_mul] at ht
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith

/-- Uniform orbit slack gives an upper bound on the mean, including repeated draws. -/
theorem density_mean [Fintype V] (p : Law V) (hb : Majorizes G f (2^190) DensityUpper) :
    (p.iid (Fin 6)).avg f ≤ -(densityMargin : ℝ) / 720 := by
  have h : (p.iid (Fin 6)).avg (Law.orbit f) ≤ -(densityMargin : ℝ) := by
    refine le_trans (Law.avg_mono _ (g := fun _ ↦ -(densityMargin : ℝ)) ?_) (le_of_eq (by simp))
    intro v
    obtain ⟨k, hk, σ, hv⟩ := six G v
    rw [← Law.orbit_perm f v σ]
    exact density_orbit hb hk hv
  unfold Law.orbit at h
  rw [Law.avg_sum] at h
  simp only [Law.exchange, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [show Nat.factorial 6 = 720 by decide] at h
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 720)).mpr (by push_cast at h; rwa [mul_comm])

end DirectedTriangle.Census
