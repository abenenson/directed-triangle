module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Finite triangle-free orientations and sampling laws

The ratios defining `cStar` use actual unweighted outdegrees. Independent draws
may coincide, so the probability of no arc includes the diagonal. The weighted
missing mass used for induction always excludes it.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

/-- Asymmetry excludes loops as well as digons. -/
structure Graph (V : Type) where
  arc : V → V → Prop
  asymm : ∀ ⦃i j⦄, arc i j → ¬ arc j i
  triangle : ∀ ⦃i j k⦄, arc i j → arc j k → ¬ arc k i

variable {V : Type} [Fintype V]

/-- Minimum outdegree divided by order. -/
def ratio [Nonempty V] (G : Graph V) : ℝ :=
  ((Finset.univ.inf' Finset.univ_nonempty fun x ↦
    (Finset.univ.filter (G.arc x)).card : ℕ) : ℝ) / Fintype.card V

/-- The set of attainable finite ratios. -/
def ratios : Set ℝ :=
  {r | ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : Graph W), ratio G = r}

/-- Supremum over all finite nonempty triangle-free orientations. -/
def cStar : ℝ := sSup ratios

/-- Finite probability distribution. -/
structure Law (W : Type) [Fintype W] where
  weight : W → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

/-- Indicator with real values. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

/-- Ordered missing mass. Equal endpoints are excluded. -/
def missing (G : Graph V) (w : V → ℝ) : ℝ :=
  ∑ x, w x * ∑ y, w y * ind (x ≠ y ∧ ¬G.arc x y ∧ ¬G.arc y x)

/-- Out-weight for an arbitrary vector. -/
def out (G : Graph V) (w : V → ℝ) (x : V) : ℝ :=
  ∑ y, w y * ind (G.arc x y)

namespace Law

variable (p : Law V)

/-- Average of a function of one draw. -/
def avg (f : V → ℝ) : ℝ := ∑ x, p.weight x * f x

/-- Probability of an event. -/
def mass (U : V → Prop) : ℝ := p.avg fun x ↦ ind (U x)

/-- Probability of drawing two members with neither arc present. -/
def holes (G : Graph V) (U : V → Prop) : ℝ :=
  p.avg fun x ↦ p.mass fun y ↦ U x ∧ U y ∧ ¬G.arc x y ∧ ¬G.arc y x

/-- An internal degree floor on the whole set, in ambient probability units. -/
def Floor (G : Graph V) (U : V → Prop) (s : ℝ) : Prop :=
  ∀ x, U x → s ≤ p.mass (fun y ↦ U y ∧ G.arc x y)

/-- The local induction conclusions for a set of sample vertices. -/
structure Bounds (G : Graph V) (U : V → Prop) (b α : ℝ) : Prop where
  degree : ∀ k, (∃ x, U x) → p.Floor G U k → k ≤ b * p.mass U
  hole : ∀ k, 0 < k → (∃ x, U x) → p.Floor G U k → k ^ 2 ≤ α * p.holes G U

end Law

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind
  split <;> norm_num

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · simp [ind, hp, h hp]
  · simpa [ind, hp] using ind_nonneg Q

omit [Fintype V] in
theorem Graph.loopless (G : Graph V) (x : V) : ¬ G.arc x x :=
  fun h ↦ G.asymm h h

namespace Law

variable (p : Law V)

@[simp] theorem avg_const (c : ℝ) : p.avg (fun _ ↦ c) = c := by
  rw [avg, ← Finset.sum_mul, p.total, one_mul]

theorem avg_add (f g : V → ℝ) :
    p.avg (fun x ↦ f x + g x) = p.avg f + p.avg g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (f g : V → ℝ) :
    p.avg (fun x ↦ f x - g x) = p.avg f - p.avg g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_mul (c : ℝ) (f : V → ℝ) :
    p.avg (fun x ↦ c * f x) = c * p.avg f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem avg_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) : p.avg f ≤ p.avg g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem avg_nonneg {f : V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.avg f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (p.nonneg x) (h x)

theorem mass_mono {U W : V → Prop} (h : ∀ x, U x → W x) : p.mass U ≤ p.mass W :=
  p.avg_mono fun x ↦ ind_mono (h x)

theorem mass_nonneg (U : V → Prop) : 0 ≤ p.mass U :=
  p.avg_nonneg fun _ ↦ ind_nonneg _

theorem mass_le_one (U : V → Prop) : p.mass U ≤ 1 := by
  have h := p.mass_mono (U := U) (W := fun _ ↦ True) fun _ _ ↦ trivial
  simpa [mass, ind] using h

theorem mass_union (U W : V → Prop) :
    p.mass (fun x ↦ U x ∨ W x) ≤ p.mass U + p.mass W := by
  unfold mass
  rw [← avg_add]
  apply avg_mono
  intro x
  by_cases hu : U x <;> by_cases hw : W x <;> norm_num [ind, hu, hw]

theorem holes_nonneg (G : Graph V) (U : V → Prop) : 0 ≤ p.holes G U :=
  p.avg_nonneg fun _ ↦ p.mass_nonneg _

theorem holes_mono (G : Graph V) {U W : V → Prop} (h : ∀ x, U x → W x) :
    p.holes G U ≤ p.holes G W :=
  p.avg_mono fun x ↦ p.mass_mono fun y h' ↦ ⟨h x h'.1, h y h'.2.1, h'.2.2⟩

/-- Uniform draws count each vertex once. -/
def uniform (W : Type) [Fintype W] [Nonempty W] : Law W where
  weight _ := (Fintype.card W : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have h : (Fintype.card W : ℝ) ≠ 0 := by positivity
    simp [h]

theorem uniform_mass [Nonempty V] (U : V → Prop) :
    (uniform V).mass U = ((Finset.univ.filter U).card : ℝ) / Fintype.card V := by
  simp only [mass, avg, uniform, ← Finset.mul_sum, ind, Finset.sum_boole, div_eq_inv_mul]

end Law

theorem ratios_nonempty : ratios.Nonempty := by
  let G : Graph Unit := ⟨fun _ _ ↦ False, by simp, by simp⟩
  exact ⟨ratio G, Unit, inferInstance, inferInstance, G, rfl⟩

/-- A single common exclusion below the target suffices for strictness. -/
theorem strict_of_exclusion {d t : ℝ} (hlt : d < t)
    (exclude : ∀ (W : Type) [Fintype W] [Nonempty W] (G : Graph W),
      ¬ ∀ x, d ≤ (Law.uniform W).mass (G.arc x)) : cStar < t := by
  refine lt_of_le_of_lt (csSup_le ratios_nonempty ?_) hlt
  rintro _ ⟨W, fw, nw, G, rfl⟩
  obtain ⟨x, hx⟩ := not_forall.mp (exclude W G)
  rw [Law.uniform_mass] at hx
  apply le_trans _ (le_of_not_ge hx)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Finset.inf'_le _ (Finset.mem_univ x))

end DirectedTriangle
