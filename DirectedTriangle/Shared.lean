module
public import DirectedTriangle.Orbit

/-! # Shared pair events for nested predictors -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

variable {V I : Type} (G : Graph V)

/-- At least one outer set pays for this pair, including ties. -/
def joint (U : I → V → Prop) (x y : V) : Prop :=
  (∃ i, U i x ∧ U i y) ∧ ¬G.arc x y ∧ ¬G.arc y x

theorem joint_empty (U : Empty → V → Prop) (x y : V) :
    ind (joint G U x y) = 0 := by simp [ind, joint]

theorem joint_le_union (U : I → V → Prop) (x y : V) :
    ind (joint G U x y) ≤ ind ((∃ i, U i x) ∧ (∃ i, U i y) ∧ ¬G.arc x y ∧ ¬G.arc y x) := by
  apply ind_mono
  rintro ⟨⟨i, hx, hy⟩, h⟩
  exact ⟨⟨i, hx⟩, ⟨i, hy⟩, h⟩

/-- A largest member gives the same event as the union, in particular for nested sets. -/
theorem joint_largest (U : I → V → Prop) (i : I) (h : ∀ j x, U j x → U i x) (x y : V) :
    joint G U x y ↔ U i x ∧ U i y ∧ ¬G.arc x y ∧ ¬G.arc y x := by
  constructor
  · rintro ⟨⟨j, a, b⟩, c⟩
    exact ⟨h j x a, h j y b, c⟩
  · exact fun ⟨a, b, c⟩ ↦ ⟨⟨i, a, b⟩, c⟩

theorem joint_two (U : Bool → V → Prop) (x y : V) :
    ind (joint G U x y) =
      ind (U false x ∧ U false y ∧ ¬G.arc x y ∧ ¬G.arc y x) +
      ind (U true x ∧ U true y ∧ ¬G.arc x y ∧ ¬G.arc y x) -
      ind ((U false x ∧ U true x) ∧ (U false y ∧ U true y) ∧ ¬G.arc x y ∧ ¬G.arc y x) := by
  have inc (A B : Prop) : ind (A ∨ B) = ind A + ind B - ind (A ∧ B) := by
    by_cases a : A <;> by_cases b : B <;> norm_num [ind, a, b]
  let E := fun i ↦ U i x ∧ U i y ∧ ¬G.arc x y ∧ ¬G.arc y x
  rw [show joint G U x y = (E false ∨ E true) by
    simp only [joint, Bool.exists_bool, E, or_and_right, and_assoc]]
  rw [inc]
  simp only [E, and_assoc, and_left_comm, and_comm, and_self]

namespace Law
variable [Fintype V] (p : Law V) {α b t : ℝ}

/-- Conditional on the roots, any pair event that pays for all active deficits suffices. -/
theorem pair_predictor (J R : V → V → Prop) (r : V → ℝ)
    (hr : ∀ x, 0 ≤ r x) (ha : 0 ≤ α)
    (h : ∀ x, 0 < r x → t - p.mass (R x) ≤ Real.sqrt (α * p.avg (fun i ↦ p.mass (J i)))) :
    0 ≤ p.avg (fun x ↦ p.avg fun y ↦
      α * ind (J x y) + r x * (2 * (ind (R x y) - t) + r y)) := by
  let q := p.avg fun x ↦ p.mass (J x)
  let H := Real.sqrt (α * q)
  have he : H ^ 2 = α * q :=
    Real.sq_sqrt (mul_nonneg ha (p.avg_nonneg fun _ ↦ p.mass_nonneg _))
  have hl : p.avg (fun x ↦ (p.avg r - 2 * H) * r x) ≤
      p.avg (fun x ↦ r x * (2 * (p.mass (R x) - t) + p.avg r)) := by
    apply p.avg_mono
    intro x
    rcases (hr x).eq_or_lt with e | hx
    · simp [← e]
    · have hd : t - p.mass (R x) ≤ H := h x hx
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  rw [p.avg_mul] at hl
  simp only [avg_add, avg_sub, avg_mul, avg_const]
  change 0 ≤ α * q + p.avg (fun x ↦ r x * (2 * (p.mass (R x) - t) + p.avg r))
  nlinarith [sq_nonneg (p.avg r - H)]

/-- After fixing four roots the fifth draw selects a witnessed inner set.
Each active choice must have the local bound and fit inside one family member.
Only one pair test is charged even when many members contain both draws. -/
theorem shared_predictor (U : I → V → Prop) (F : V → Upset (Fin 5))
    (v : V → Fin 5 → V) (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) (ha : 0 ≤ α)
    (hf : ∀ x, t ≤ p.mass (G.arc x))
    (active : ∀ x, 0 < r x → (F x).Witness (v x) G ∧
      p.Bounds G ((F x).inside (v x) G) b α ∧
      ∃ i, ∀ y, (F x).inside (v x) G y → U i y) :
    0 ≤ p.avg (fun x ↦ p.avg fun y ↦ α * ind (joint G U x y) +
      r x * (2 * (ind ((F x).outside (v x) G y) - t) + r y)) := by
  apply p.pair_predictor (joint G U) (fun x ↦ (F x).outside (v x) G) r hr ha
  intro x hx
  obtain ⟨hw, hb, i, hi⟩ := active x hx
  refine ((F x).deficit (v x) hf hw ha hb hi).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ ha))
  apply p.avg_mono
  exact fun _ ↦ p.mass_mono fun _ ⟨a, b', c⟩ ↦ ⟨⟨i, a, b'⟩, c⟩

/-- The outer sets depend on the first four roots. The fifth draw selects the
inner rule. The sixth supplies both the outside test and the second prediction. -/
theorem shared_six (U : (Fin 4 → V) → I → V → Prop)
    (F : (Fin 4 → V) → V → Upset (Fin 5)) (r : (Fin 4 → V) → V → ℝ)
    (hr : ∀ a x, 0 ≤ r a x) (ha : 0 ≤ α) (hf : ∀ x, t ≤ p.mass (G.arc x))
    (active : ∀ a x, 0 < r a x → (F a x).Witness (Fin.snoc a x) G ∧
      p.Bounds G ((F a x).inside (Fin.snoc a x) G) b α ∧
      ∃ i, ∀ y, (F a x).inside (Fin.snoc a x) G y → U a i y) :
    0 ≤ (p.iid (Fin 6)).avg (fun v ↦
      let a : Fin 4 → V := Fin.init (Fin.init v)
      let x := Fin.init v (Fin.last 4)
      let y := v (Fin.last 5)
      α * ind (joint G (U a) x y) +
        r a x * (2 * (ind ((F a x).outside (Fin.init v) G y) - t) + r a y)) := by
  rw [iid_snoc, iid_snoc]
  apply avg_nonneg
  intro a
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact p.shared_predictor G (U a) (F a) (fun x ↦ Fin.snoc a x) (r a) (hr a) ha hf (active a)

end Law

/-- The successor sets of opposite roots in the directed four-cycle are disjoint
singletons. Their union would charge two additional ordered pairs. -/
theorem opposite_successors :
    ∃ (C : Graph (Fin 4)) (U : Bool → Fin 4 → Prop),
      (∀ i j, C.arc i j ↔ i + 1 = j) ∧ U false = C.arc 0 ∧ U true = C.arc 2 ∧
      (Law.uniform (Fin 4)).avg (fun x ↦ (Law.uniform (Fin 4)).mass (joint C U x)) = 1 / 8 ∧
      (Law.uniform (Fin 4)).holes C (fun x ↦ ∃ i, U i x) = 1 / 4 := by
  let C : Graph (Fin 4) := ⟨fun i j ↦ i + 1 = j, by decide +kernel, by decide +kernel⟩
  let U : Bool → Fin 4 → Prop := fun i ↦ if i then C.arc 2 else C.arc 0
  refine ⟨C, U, fun _ _ ↦ Iff.rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [Law.holes, Law.mass, Law.avg, Law.uniform, joint, Bool.exists_bool, U, C,
      Fin.sum_univ_succ, ind]

end DirectedTriangle
