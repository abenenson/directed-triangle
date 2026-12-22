module
public import DirectedTriangle.Graph

/-! # Local inequalities and averaged nested predictors

A witnessed upset supplies a lower bound on the mass outside the neighborhood.
The hole in the enclosing set pays once for all inner tests, even when the
choice of the inner test depends on the fifth draw.
-/

@[expose] public section
noncomputable section
namespace DirectedTriangle

variable {V I : Type} {G : Graph V}

/-- A monotone family of sets of root positions. -/
structure Upset (ι : Type) where
  hit : Set ι → Prop
  mono : ∀ ⦃A B⦄, A ⊆ B → hit A → hit B

namespace Upset

variable (F : Upset I) (v : I → V)

/-- Positions whose images point into a vertex. -/
def inside (G : Graph V) (y : V) : Prop := F.hit {i | G.arc (v i) y}

/-- Positions allowing an incoming arc, including nonadjacencies. -/
def envelope (G : Graph V) (y : V) : Prop := F.hit {i | ¬ G.arc y (v i)}

/-- The part of the envelope outside the neighborhood. -/
def outside (G : Graph V) (y : V) : Prop := F.envelope v G y ∧ ¬ F.inside v G y

/-- A witness ensures a degree bound even for an empty neighborhood. -/
def Witness (G : Graph V) : Prop :=
  ∃ j, F.hit {i | i = j ∨ G.arc (v i) (v j)}

theorem inside_envelope {x : V} (h : F.inside v G x) : F.envelope v G x :=
  F.mono (fun _ hi ↦ G.asymm hi) h

theorem step {x y : V} (h : F.inside v G x) (a : G.arc x y) :
    F.envelope v G y :=
  F.mono (fun _ hi ↦ G.triangle hi a) h

theorem witness_step (h : F.Witness v G) :
    ∃ x, ∀ y, G.arc x y → F.envelope v G y := by
  obtain ⟨j, hj⟩ := h
  refine ⟨v j, fun y a ↦ F.mono ?_ hj⟩
  rintro i (rfl | hi)
  · exact G.asymm a
  · exact G.triangle hi a

variable [Fintype V] {p : Law V} {t b α : ℝ}

theorem internal (h : ∀ x, t ≤ p.mass (G.arc x)) :
    p.Floor G (F.inside v G) (t - p.mass (F.outside v G)) := by
  intro x hx
  apply sub_le_iff_le_add.mpr
  refine (h x).trans (le_trans (p.mass_mono ?_) (p.mass_union _ _))
  intro y a
  by_cases hy : F.inside v G y
  · exact Or.inl ⟨hy, a⟩
  · exact Or.inr ⟨F.step v hx a, hy⟩

theorem inhabited (h : ∀ x, t ≤ p.mass (G.arc x)) (hw : F.Witness v G)
    (hs : 0 < t - p.mass (F.outside v G)) : ∃ x, F.inside v G x := by
  obtain ⟨x, hx⟩ := F.witness_step v hw
  by_contra! hempty
  have := (h x).trans (p.mass_mono (W := F.outside v G) fun y a ↦ ⟨hx y a, hempty y⟩)
  linarith

/-- The linear rule includes the exceptional full-support case. -/
theorem linear (h : ∀ x, t ≤ p.mass (G.arc x)) (hw : F.Witness v G)
    (hb : 0 ≤ b) (ht : t ≤ b) (ht' : t ≤ 1)
    (bound : p.Bounds G (F.inside v G) b α ∨ ∀ y, F.envelope v G y) :
    t ≤ p.mass (F.outside v G) + b * p.mass (F.inside v G) := by
  rcases bound with hB | he
  · by_cases hs : 0 < t - p.mass (F.outside v G)
    · linarith [hB.degree _ (F.inhabited v h hw hs) (F.internal v h)]
    · linarith [mul_nonneg hb (p.mass_nonneg (F.inside v G))]
  · have hu := p.mass_union (F.outside v G) (F.inside v G)
    have e : (fun x ↦ F.outside v G x ∨ F.inside v G x) = fun _ ↦ True := by
      funext x
      simp [outside, he x, or_comm, Classical.em]
    rw [e] at hu
    have one : p.mass (fun _ ↦ True) = 1 := by simp [Law.mass, ind]
    rw [one] at hu
    nlinarith [p.mass_le_one (F.inside v G), p.mass_nonneg (F.inside v G)]

/-- The deficit for any witnessed inner set is bounded by the same outer hole. -/
theorem deficit (h : ∀ x, t ≤ p.mass (G.arc x)) (hw : F.Witness v G)
    (ha : 0 ≤ α) (bound : p.Bounds G (F.inside v G) b α)
    {U : V → Prop} (sub : ∀ x, F.inside v G x → U x) :
    t - p.mass (F.outside v G) ≤ Real.sqrt (α * p.holes G U) := by
  by_cases hs : 0 < t - p.mass (F.outside v G)
  · exact Real.le_sqrt_of_sq_le
      ((bound.hole _ hs (F.inhabited v h hw hs) (F.internal v h)).trans
        (mul_le_mul_of_nonneg_left (p.holes_mono G sub) ha))
  · exact (le_of_not_gt hs).trans (Real.sqrt_nonneg _)

end Upset

namespace Law

variable [Fintype V] (p : Law V) {α t : ℝ}

/-- Averaged nested predictor inequality, conditional on the first four draws.
The second draw in the display is fresh for the outside test. -/
theorem mean_predictor (G : Graph V) (U : V → Prop) (R : V → V → Prop)
    (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) (ha : 0 ≤ α)
    (h : ∀ x, 0 < r x → t - p.mass (R x) ≤ Real.sqrt (α * p.holes G U)) :
    0 ≤ p.avg (fun x ↦ p.avg fun y ↦
      α * ind (U x ∧ U y ∧ ¬G.arc x y ∧ ¬G.arc y x) +
        r x * (2 * (ind (R x y) - t) + r y)) := by
  let H := Real.sqrt (α * p.holes G U)
  have hs : H ^ 2 = α * p.holes G U :=
    Real.sq_sqrt (mul_nonneg ha (p.holes_nonneg G U))
  have hl : p.avg (fun x ↦ -(2 * H) * r x) ≤
      p.avg (fun x ↦ r x * (2 * (p.mass (R x) - t))) := by
    apply p.avg_mono
    intro x
    rcases (hr x).eq_or_lt with he | hp
    · simp [← he]
    · have hd : t - p.mass (R x) ≤ H := h x hp
      nlinarith
  rw [p.avg_mul] at hl
  simp only [avg_add, avg_sub, avg_mul, avg_const]
  change 0 ≤ α * p.holes G U + p.avg (fun x ↦
    r x * (2 * (p.mass (R x) - t) + p.avg r))
  simp only [mul_add, avg_add]
  have eq : p.avg (fun x ↦ r x * p.avg r) = p.avg r * p.avg r := by
    simp only [avg, ← mul_assoc, Finset.sum_mul]
  rw [eq]
  nlinarith [sq_nonneg (p.avg r - H)]

/-- The older filtered predictor. A positive outgoing event needs an upper
bound on its probability, whereas a complement can use a degree floor. -/
theorem filtered_predictor (G : Graph V) (U F : V → Prop) (R : V → V → Prop)
    (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) (ha : 0 ≤ α)
    {ρ : ℝ} (hf : p.mass F ≤ ρ)
    (h : ∀ x, 0 < r x → F x ∧ t - p.mass (R x) ≤ Real.sqrt (α * p.holes G U)) :
    0 ≤ ρ * (α * p.holes G U) +
      p.avg (fun x ↦ r x * (2 * (p.mass (R x) - t) + r x)) := by
  let H := Real.sqrt (α * p.holes G U)
  have hn := mul_nonneg ha (p.holes_nonneg G U)
  have hs : H ^ 2 = α * p.holes G U := Real.sq_sqrt hn
  have hl : p.avg (fun x ↦ -(α * p.holes G U) * ind (F x)) ≤
      p.avg (fun x ↦ r x * (2 * (p.mass (R x) - t) + r x)) := by
    apply p.avg_mono
    intro x
    rcases (hr x).eq_or_lt with he | hp
    · rw [← he, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (ind_nonneg _)
    · obtain ⟨fx, hd⟩ := h x hp
      change t - p.mass (R x) ≤ H at hd
      rw [show ind (F x) = 1 by simp [ind, fx], mul_one]
      nlinarith [sq_nonneg (r x - H)]
  rw [p.avg_mul] at hl
  unfold mass at hf
  nlinarith [mul_le_mul_of_nonneg_left hf hn]

end Law
end DirectedTriangle
