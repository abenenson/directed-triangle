module
public import DirectedTriangle.Initial

/-! # A mass ceiling for the opening density test

A tight predecessor suffices for the first test. No sharp estimate
of the multiplier energy is needed here. Asymmetry alone gives
twice the arc mass at most the square of the total mass.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

variable {V : Type} [Fintype V]

def arcMass (G : Graph V) (w : V → ℝ) := ∑ i, w i * out G w i

theorem account (G : Graph V) (w : V → ℝ) :
    (∑ i, w i)^2 = 2 * arcMass G w + missing G w + ∑ i, w i * w i := by
  have back : (∑ i, w i * ∑ j, w j * ind (G.arc j i)) = arcMass G w := by
    simp only [arcMass, out, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  rw [sq, two_mul]
  conv => rhs; lhs; lhs; rhs; rw [← back]
  unfold arcMass out missing
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_add]
  congr 1
  have diag : w i = ∑ j, w j * ind (i = j) := by simp [ind]
  conv => rhs; rhs; rw [diag]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp [ind, G.loopless]
  by_cases a : G.arc i j
  · simp [ind, a, G.asymm a, h]
  by_cases b : G.arc j i <;> simp [ind, a, b, h]

theorem arcMass_le (G : Graph V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    2 * arcMass G x ≤ (∑ i, x i)^2 := by
  rw [account]
  exact le_trans (le_add_of_nonneg_right (show 0 ≤ missing G x from
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (gap_nonneg G hx i)))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))

variable {G : Graph V} {x : V → ℝ} {g : ℝ}

/-- All successors of j, and j itself, are either successors of i
or missing from i when i points to j. -/
theorem successor_charge (hx : ∀ i, 0 ≤ x i) {i j : V} (a : G.arc i j) :
    x j + out G x j ≤ out G x i + gap G x i := by
  have diag : x j = ∑ k, x k * ind (j = k) := by simp [ind]
  conv => lhs; lhs; rw [diag]
  unfold out gap
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases e : j = k
  · subst k
    simp [ind, G.loopless, a]
  by_cases b : G.arc j k
  · have hn : i ≠ k := by rintro rfl; exact G.asymm a b
    by_cases f : G.arc i k <;> simp [ind, e, b, f, hn, G.triangle a b]
  · simp only [show ind (j = k) = 0 by simp [e, ind],
      show ind (G.arc j k) = 0 by simp [b, ind], mul_zero, add_zero]
    exact add_nonneg (mul_nonneg (hx _) (ind_nonneg _)) (mul_nonneg (hx _) (ind_nonneg _))

def penalty (G : Graph V) {x : V → ℝ} (p : Tight G x → ℝ) (j : V) :=
  ∑ i, p i * ind (i.val ≠ j ∧ ¬G.arc i.val j ∧ ¬G.arc j i.val)

theorem Core.pointwise (h : Core g G x) (p : Tight G x → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ j, ∑ i, p i * ind (G.arc i.val j) = gap G x j) (j : V) :
    x j + out G x j ≤ 1 + (gap G x j + penalty G p j) := by
  have hex : ∃ i : Tight G x, G.arc i.val j := by
    by_contra! hn
    have he := hw j
    simp [ind, hn] at he
    linarith [h.gap_pos j]
  obtain ⟨i,a⟩ := hex
  apply (successor_charge h.nonneg a).trans
  rw [i.property, ← hw, ← hw]
  apply add_le_add_right
  unfold penalty
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  by_cases b : G.arc l.val i.val
  · have e : l.val ≠ j := by rintro rfl; exact G.asymm b a
    by_cases f : G.arc l.val j <;> simp [ind, b, e, f, G.triangle b a]
  · rw [show ind (G.arc l.val i.val) = 0 by simp [b, ind], mul_zero]
    exact add_nonneg (mul_nonneg (hp _) (ind_nonneg _)) (mul_nonneg (hp _) (ind_nonneg _))

theorem penalty_sum (p : Tight G x → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ j, ∑ i, p i * ind (G.arc i.val j) = gap G x j) :
    2 * (∑ j, x j * penalty G p j) ≤ (∑ i, p i)^2 := by
  let H : Graph (Tight G x) := {
    arc i j := G.arc j.val i.val
    asymm := fun ⦃_ _⦄ a ↦ G.asymm a
    triangle := fun ⦃_ _ _⦄ a b ↦ G.triangle b a }
  have e : (∑ j, x j * penalty G p j) = arcMass H p := by
    simp only [penalty, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    change _ = p i * (∑ j, p j * ind (G.arc j.val i.val))
    rw [hw]
    simp only [gap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  rw [e]
  exact arcMass_le H hp

theorem Core.mass_lt_five [Nonempty V] (h : Core g G x) (hg : g ≤ 2643/1000) :
    ∑ i, x i < 5 := by
  obtain ⟨p,hp,ht,hw⟩ := h.multipliers
  have hs := penalty_sum p hp hw
  rw [ht] at hs
  have le := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
    mul_le_mul_of_nonneg_left (h.pointwise p hp hw j) (h.nonneg j))
  simp only [mul_add, mul_one, Finset.sum_add_distrib] at le
  change (∑ j, x j*x j) + arcMass G x ≤ (∑ i, x i) +
    (missing G x + ∑ j, x j * penalty G p j) at le
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ mul_self_nonneg (x i))
  have hc := h.cost_pos
  have he := h.low.trans hg
  have hm : (∑ i, x i)^2 ≤ 2*(∑ i, x i) + 3*missing G x + (missing G x)^2 := by
    linarith [account G x]
  by_contra! hh
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (add_nonneg hc.le (by norm_num : (0:ℝ) ≤ 2643/1000))]

end DirectedTriangle
