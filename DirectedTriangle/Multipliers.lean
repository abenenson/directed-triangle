module
public import DirectedTriangle.Minimum
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Ring

/-! # Nonnegative multipliers on the tight rows

Separating the vector of missing masses from a compact simplex image gives
an explicit feasible descent direction. The objective is quadratic, so only
a first-order sign and continuity of the remainder are needed.
-/

@[expose] public section
noncomputable section
open scoped Classical Topology
open Filter
namespace DirectedTriangle

variable {V : Type} [Fintype V] {G : Graph V} {x : V → ℝ} {g : ℝ}

/-- Ordered missing mass is the diagonal of a symmetric bilinear form. -/
def cross (G : Graph V) (x y : V → ℝ) := ∑ i, x i * gap G y i

theorem cross_swap (G : Graph V) (x y : V → ℝ) : cross G x y = cross G y x := by
  simp only [cross, gap, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, show (j ≠ i ∧ ¬G.arc j i ∧ ¬G.arc i j) =
      (i ≠ j ∧ ¬G.arc i j ∧ ¬G.arc j i) by simp [ne_comm, and_comm]]

theorem cross_add (G : Graph V) (x v y : V → ℝ) (a : ℝ) :
    cross G (fun i ↦ x i + a * v i) y = cross G x y + a * cross G v y := by
  simp [cross, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem expansion (G : Graph V) (x v : V → ℝ) (a : ℝ) :
    missing G (fun i ↦ x i + a * v i) =
      missing G x + a * (2 * cross G v x + a * missing G v) := by
  change cross G (fun i ↦ x i + a * v i) (fun i ↦ x i + a * v i) =
     cross G x x + a * (2 * cross G v x + a * cross G v v)
  rw [cross_add, cross_swap G x, cross_add, cross_swap G v (fun i ↦ x i + a * v i),
    cross_add, cross_swap G x v]
  ring

theorem Core.variation (h : Core g G x) (v : V → ℝ)
    (hv : ∀ i, out G x i = 1 → 0 ≤ out G v i) : 0 ≤ cross G v x := by
  by_contra! hn
  let y (a : ℝ) (i : V) := x i + a * v i
  have hn' : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ i, 0 < y a i := by
    refine eventually_all.mpr fun i ↦ ?_
    have hc : Continuous (fun a ↦ y a i) := by unfold y; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa [y] using h.positive i))
  have hf : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, 1 ≤ out G (y a) i := by
    refine eventually_all.mpr fun i ↦ ?_
    have e (a : ℝ) : out G (y a) i = out G x i + a * out G v i := by
      simp [out, y, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    rcases (h.floor i).eq_or_lt with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with a ha
      rw [e, hi]
      exact le_add_of_nonneg_right (mul_nonneg (le_of_lt ha) (hv i hi.symm))
    · have hc : Continuous (fun a ↦ out G (y a) i) := by unfold out y; fun_prop
      have he : ∀ᶠ a in 𝓝 (0 : ℝ), 1 < out G (y a) i :=
        hc.continuousAt.eventually (lt_mem_nhds (by simpa [e] using hi))
      exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ ha ↦ ha.le
  have hc : Continuous (fun a ↦ 2 * cross G v x + a * missing G v) := by fun_prop
  have hl : ∀ᶠ a in 𝓝 (0 : ℝ), 2 * cross G v x + a * missing G v < 0 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp; linarith))
  obtain ⟨a, ha, hy, hu, hd⟩ := (eventually_mem_nhdsWithin.and
    ((hn'.filter_mono nhdsWithin_le_nhds).and
      (hf.and (hl.filter_mono nhdsWithin_le_nhds)))).exists
  have ho := h.opt (y a) ⟨fun i ↦ (hy i).le, hu⟩
  unfold y at ho
  rw [expansion] at ho
  exact (not_lt_of_ge ho) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ha hd))

/-- Indices of tight constraints. -/
abbrev Tight (G : Graph V) (x : V → ℝ) := {i // out G x i = 1}

/-- A weighted combination of the incidence rows. -/
def rows (G : Graph V) (x : V → ℝ) : (Tight G x → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun q j := ∑ i, q i * (missing G x * ind (G.arc i.val j))
  map_add' u v := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by ext; simp [Finset.mul_sum, mul_assoc]

theorem eval_form (f : StrongDual ℝ (V → ℝ)) (w : V → ℝ) :
    ∑ j, f (Pi.single j 1) * w j = f w := by
  have e : ∑ j, w j • (Pi.single j (1 : ℝ) : V → ℝ) = w := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [← e]
  simp [map_sum, mul_comm]

theorem Core.cost_pos [Nonempty V] (h : Core g G x) : 0 < missing G x :=
  Finset.sum_pos (fun i _ ↦ mul_pos (h.positive i) (h.gap_pos i)) Finset.univ_nonempty

/-- Exact complementary multipliers. -/
theorem Core.multipliers [Nonempty V] (h : Core g G x) :
    ∃ p : Tight G x → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = missing G x ∧
      ∀ j, ∑ i, p i * ind (G.arc i.val j) = gap G x j := by
  let S := Set.Icc (0 : Tight G x → ℝ) 1 ∩ {p | ∑ i, p i = 1}
  have cs : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have cv : Convex ℝ S := by
    refine (convex_Icc _ _).inter ?_
    intro u hu v hv a b _ _ hab
    change ∑ i, u i = 1 at hu
    change ∑ i, v i = 1 at hv
    change ∑ i, (a • u + b • v) i = 1
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, hu, hv] using hab
  let K := rows G x '' S
  have mem : gap G x ∈ K := by
    by_contra hn
    have hc : IsCompact K := cs.image
      (rows G x).continuous_of_finiteDimensional
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_point_closed
      (cv.linear_image (rows G x)) hc.isClosed hn
    let v (j : V) := missing G x * f (Pi.single j 1) - u * x j
    have lin (w : V → ℝ) : ∑ j, v j * w j =
        missing G x * f w - u * ∑ j, x j * w j := by
      rw [← eval_form f w]
      simp only [v, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
    have hn' := h.variation v (by
      intro i hi
      let t : Tight G x := ⟨i, hi⟩
      have he : rows G x (Pi.single t 1) =
          missing G x • (fun j ↦ ind (G.arc i j)) := by
        ext j
        simp [rows, Pi.single_apply, t]
      have hs : (Pi.single t 1 : Tight G x → ℝ) ∈ S := by
        refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, by simp⟩ <;>
          simp [Pi.single_apply] <;> split <;> norm_num
      have ha := hu _ ⟨_, hs, he⟩
      rw [map_smul, smul_eq_mul] at ha
      unfold out
      rw [lin, show ∑ j, x j * ind (G.arc i j) = 1 from hi, mul_one]
      exact sub_nonneg.mpr ha.le)
    unfold cross at hn'
    rw [lin] at hn'
    change 0 ≤ missing G x * f (gap G x) - u * missing G x at hn'
    nlinarith [mul_lt_mul_of_pos_left hf h.cost_pos]
  obtain ⟨q, hq, eq⟩ := mem
  refine ⟨fun i ↦ q i * missing G x, fun i ↦ mul_nonneg (hq.1.1 i) h.cost_pos.le, ?_, ?_⟩
  · rw [← Finset.sum_mul, hq.2, one_mul]
  · intro j
    simpa [rows, mul_assoc] using congrFun eq j

end DirectedTriangle
