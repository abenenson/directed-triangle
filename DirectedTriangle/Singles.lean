module
public import DirectedTriangle.Linear

/-! # Linear terms after a fixed five-draw prefix -/

@[expose] public section
namespace DirectedTriangle
open Census

structure Cut where
  weight : ℕ
  family : Family 5
  witness : Fin 5

structure Singles where
  degree : ℕ → ℕ
  cuts : ℕ → List Cut

namespace Singles

variable (s : Singles) (c : Stage)

def bias := 2^100

def vec (w : ℕ) : Vec :=
  (Vec.mul (s.degree w) bias (c.arc 0)).add
    (Vec.sum (s.cuts w) (fun l ↦ Vec.scale l.weight (c.linearVec l.family)))

def test (w : ℕ) :=
  (c.regular || bias ≤ s.degree w) &&
    (s.cuts w).all (fun l ↦ l.family.witness w l.witness)

noncomputable def value {V : Type} (G : Graph V) (w : ℕ) (v : Fin 5 → V) (y : V) : ℝ :=
  ((s.degree w : ℝ) - bias) * c.arcValue G (v 0) y +
    ((s.cuts w).map fun l ↦ (l.weight : ℝ) * c.linearValue G l.family v y).sum

noncomputable def part : Part where
  vec w := s.vec c (root5 w)
  test w := s.test c (root5 w)
  score G a b d e x := s.value c G (G.five a b d e x) (tuple5 a b d e x)

theorem tuple_id {V : Type} (v : Fin 5 → V) : tuple5 (v 0) (v 1) (v 2) (v 3) (v 4) = v := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem correct : (s.part c).Correct := by
  intro V G v w hv _ y z hz hy
  change (s.vec c (root5 w)).Eval z (s.value c G _ _ _)
  rw [hv.word, tuple_id]
  have h : Family.Sees G v y z := hy
  refine Vec.Eval.add ((c.arc_eval (by decide) hz h 0).mul _ _ hz) ?_ hz
  exact Vec.sum_eval (g := fun l : Cut ↦ (l.weight : ℝ) * c.linearValue G l.family v y)
    hz fun l _ ↦ (c.linear_eval _ (by decide) hz h).scale _ hz

theorem positive : (s.part c).Positive c := by
  intro V fv G p hc ht
  apply p.avg_nonneg
  intro a
  apply p.avg_nonneg
  intro b
  apply p.avg_nonneg
  intro d
  apply p.avg_nonneg
  intro e
  apply p.avg_nonneg
  intro x
  obtain ⟨h, hv⟩ := ht a b d e x
  let w := G.five a b d e x
  let v := tuple5 a b d e x
  have hw : s.test c w = true := by
    change s.test c (root5 w) = true at h
    have eq : root5 w = w := hv.word
    rwa [eq] at h
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hw
  change 0 ≤ p.avg (s.value c G w v)
  unfold value
  rw [Law.avg_add, Law.avg_mul]
  apply add_nonneg
  · rcases hw.1 with hr | hle
    · rw [hc.arc_exact hr, mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)) (hc.arc_floor _)
  · apply p.avg_list_nonneg (f := fun l : Cut ↦ fun y ↦
      (l.weight : ℝ) * c.linearValue G l.family v y)
    intro l hl
    rw [Law.avg_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hc.linear_mean (Family.witnessed hv (hw.2 l hl)))

end Singles
end DirectedTriangle
