module
public import DirectedTriangle.Auxiliary
public import DirectedTriangle.SecondScore

/-! # Weighted exclusion at every order from the two checks -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle.Second

/-- The critical-order argument accepts arbitrary laws, including zero-weight vertices. -/
theorem law_exclusion (hd : ∀ k < 317, Density.verify k = true)
    (hr : ∀ k < 317, verify k = true) {V : Type} [Fintype V] (G : Graph V) (p : Law V)
    (hf : ∀ i, Density.degree ≤ p.mass (G.arc i)) : False := by
  have hp : 0 < Density.degree := by norm_num [Density.degree]
  obtain ⟨X, fx, H, q, hm, hq, pred⟩ := critical hp G p hf
  obtain ⟨μ, reg⟩ := trimmed hp (by norm_num [Density.degree])
    (by norm_num [Density.alpha] : 0 ≤ Density.alpha) H q pred (Density.prior hd hm) hq
  have ht : params.t = Density.degree := by norm_num [Stage.t, params, Density.degree]
  have ha : params.α = Density.alpha := by norm_num [Stage.α, params, Density.alpha]
  rw [← ht, ← ha] at reg
  exact exclude hr reg

/-- Normalization turns any feasible vector into a forbidden law. There is now
no restriction on the order at which the smaller-support prior may be used. -/
theorem all_orders (hd : ∀ k < 317, Density.verify k = true)
    (hr : ∀ k < 317, verify k = true) (n : ℕ) : Minimal Density.degree n := by
  rintro _ _ ⟨V, fv, _, G, w, hw, ht, hf⟩
  let p : Law V := {
    weight := fun i ↦ w i / ∑ j, w j
    nonneg := fun i ↦ div_nonneg (hw i) ht.le
    total := by rw [← Finset.sum_div, div_self ht.ne'] }
  apply law_exclusion hd hr G p
  intro i
  simp only [Law.mass, Law.avg, p, div_mul_eq_mul_div, ← Finset.sum_div]
  exact (le_div_iff₀ ht).mpr (hf i)

end DirectedTriangle.Second
