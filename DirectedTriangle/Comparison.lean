module
public import DirectedTriangle.Predictor

/-! # Pairing the two orders of the fresh draws -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle.Predictor

variable {V : Type} (G : Graph V) (a b d e : V) (c : Stage) (u : Predictor)

/-- A single weighted term with both orders of the fresh positions. -/
def paired (x y : V) : ℝ :=
  u.weight * (u.value G a b d e c x y + u.value G a b d e c y x)

/-- Replace the product with the individual square in both orders.
The plain and mean gates pay the same hole term. -/
theorem paired_saving (h : u.gate = .mean) (x y : V) :
    paired G a b d e c {u with gate := .plain} x y - paired G a b d e c u x y =
      (u.weight : ℝ) * scale *
        (realR (u.amount G a b d e x) - realR (u.amount G a b d e y))^2 := by
  simp only [paired, value, second, h, Gate.rho, Stage.payValue, amount, outside, coeff, packed]
  ring

theorem paired_le (h : u.gate = .mean) (x y : V) :
    paired G a b d e c u x y ≤ paired G a b d e c {u with gate := .plain} x y := by
  apply sub_nonneg.mp
  rw [paired_saving G a b d e c u h]
  positivity

theorem paired_eq (h : u.gate = .mean) {x y : V}
    (he : idx G a b d e x = idx G a b d e y) :
    paired G a b d e c u x y = paired G a b d e c {u with gate := .plain} x y := by
  symm
  apply sub_eq_zero.mp
  rw [paired_saving G a b d e c u h]
  simp [amount, he]

/-- One record contributes only on its own root word. -/
def contribution (w : ℕ) (v : Fin 6 → V) : ℝ :=
  if Squares.fourIndex G (v 0) (v 1) (v 2) (v 3) = w then
    u.weight * u.value G (v 0) (v 1) (v 2) (v 3) c (v 4) (v 5)
  else 0

private def both (w : ℕ) (v : Fin 6 → V) : ℝ :=
  if Squares.fourIndex G (v 0) (v 1) (v 2) (v 3) = w then
    paired G (v 0) (v 1) (v 2) (v 3) c u (v 4) (v 5)
  else 0

private theorem paired_orbit (w : ℕ) (v : Fin 6 → V) :
    Law.orbit (both G c u w) v = 2 * Law.orbit (contribution G c u w) v := by
  let τ : Equiv.Perm (Fin 6) := Equiv.swap 4 5
  let f := fun σ : Equiv.Perm (Fin 6) ↦ contribution G c u w (v ∘ σ)
  have he : (∑ σ, f (σ * τ)) = ∑ σ, f σ :=
    Equiv.sum_comp (Equiv.mulRight τ) f
  change _ = 2 * ∑ σ, f σ
  rw [two_mul]
  calc
    _ = ∑ σ, (f σ + f (σ * τ)) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [f, both, contribution, paired, Function.comp_apply, Equiv.Perm.mul_apply,
        τ, Equiv.swap_apply_def]
      norm_num
      split <;> simp [mul_add]
    _ = _ := by rw [Finset.sum_add_distrib, he]

private theorem both_le (h : u.gate = .mean) (w : ℕ) (v : Fin 6 → V) :
    both G c u w v ≤ both G c {u with gate := .plain} w v := by
  unfold both
  split
  · exact paired_le _ _ _ _ _ _ _ h _ _
  · exact le_rfl

/-- The paired inequality holds after summing over all 720 orders. -/
theorem orbit_le (h : u.gate = .mean) (w : ℕ) (v : Fin 6 → V) :
    Law.orbit (contribution G c u w) v ≤
      Law.orbit (contribution G c {u with gate := .plain} w) v := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← paired_orbit, ← paired_orbit]
  exact Finset.sum_le_sum fun _ _ ↦ both_le G c u h w _

/-- A single strictly improved pair suffices for strict improvement in the orbit sum. -/
theorem orbit_lt (h : u.gate = .mean) (w : ℕ) (v : Fin 6 → V)
    (hw : Squares.fourIndex G (v 0) (v 1) (v 2) (v 3) = w)
    (hs : paired G (v 0) (v 1) (v 2) (v 3) c u (v 4) (v 5) <
      paired G (v 0) (v 1) (v 2) (v 3) c {u with gate := .plain} (v 4) (v 5)) :
    Law.orbit (contribution G c u w) v <
      Law.orbit (contribution G c {u with gate := .plain} w) v := by
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [← paired_orbit, ← paired_orbit]
  refine Finset.sum_lt_sum (fun _ _ ↦ both_le G c u h w _) ⟨1, Finset.mem_univ _, ?_⟩
  change both G c u w v < both G c {u with gate := .plain} w v
  simpa only [both, hw, ite_true] using hs

end DirectedTriangle.Predictor
