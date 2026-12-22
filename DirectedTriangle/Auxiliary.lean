module
public import DirectedTriangle.Chain
public import DirectedTriangle.Ceiling
public import DirectedTriangle.DensityScore

/-! # Applying the density score on a smaller critical support -/

@[expose] public section
noncomputable section
namespace DirectedTriangle.Density

def degree : ℝ := 337498996999 / 1000000000000
def alpha : ℝ := 379 / 1000

variable {V : Type} [Fintype V] {m : ℕ}

theorem context {G : Graph V} {p : Law V} (hf : ∀ i, params.t ≤ p.mass (G.arc i))
    (bounds : ∀ U, p.Bounds G U params.b params.α) : params.Context G p where
  floor := hf
  exact_degree e := by contradiction
  linear I F v hw :=
    F.linear v hf hw (by norm_num [Stage.b, params])
      (by norm_num [Stage.t, Stage.b, params]) (by norm_num [Stage.t, params])
      (Or.inl (bounds _))
  proper _ _ _ _ _ := bounds _

theorem prior (check : ∀ k < 317, verify k = true) (hm : Minimal degree m) :
    Prior V m degree alpha := by
  apply prior_of_cores hm (by norm_num [alpha])
  intro W fw nw hw H x h
  have hmass := h.mass_lt_five (by norm_num [alpha])
  have ht : 0 < params.t := by norm_num [params, Stage.t]
  have fit : params.t * (∑ i, x i) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmass.le ht.le).trans (by norm_num [params, Stage.t])
  let p := paddedLaw h.nonneg ht fit
  have init : Prior W m degree params.α :=
    initial_prior hm (by norm_num [degree]) (by norm_num [params, Stage.α])
      (by norm_num [params, Stage.α, degree])
  have ctrl := (init.controls hw (d := params.b) (by norm_num [degree, params, Stage.b]) H).pad
    (by norm_num [params, Stage.b])
  have bnd := fun U ↦ (p.chain 100000).chain_bounds H.pad 100000 U params.alpha_nonneg ctrl
  have floor := p.chain_degree H.pad 100000 (h.toUnitFloor.pad_floor ht fit)
  apply exclude check (context floor bnd) bnd
  apply (p.chain_holes H.pad 100000).trans
  unfold p
  rw [padded_missing]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.low (sq_nonneg params.t)) le_rfl).trans
    (by norm_num [params, Stage.t, alpha, ceiling])

end DirectedTriangle.Density
