module
public import DirectedTriangle.Tangent

/-! # Two-root squares times fixed tangents -/

@[expose] public section
namespace DirectedTriangle
open Census

structure SquareTangent where
  gram : MatrixBlock 9
  term : Tangent 2

namespace SquareTangent
variable (u : SquareTangent) (c : Stage)

def vec (w : ℕ) :=
  Vec.mul (Gram.read (u.gram.val.mat (field w 1 + 3*field w 2))
    (field w 3 + 3*field w 4)) Gram.bias (u.term.vec c (left4 w))

noncomputable def value {V : Type} (G : Graph V) (a b d e x y : V) :=
  u.gram.val.value (G.digit a d + 3*G.digit b d) (G.digit a e + 3*G.digit b e) *
    u.term.value c G (twoRoots a b) x y

theorem eval {V : Type} {G : Graph V} {v : Fin 5 → V} {y : V} {w z : ℕ}
    (hv : Matches G v (edge w)) (hz : z < 243) (hy : Column G v y z) :
    (u.vec c w).Eval z (u.value c G (v 0) (v 1) (v 2) (v 3) (v 4) y) := by
  have h := reading hv hy
  have he := hy.take (by decide : 2 ≤ 5)
  rw [take_two] at he
  have hi : left4 w < 243 := by
    rw [hv.left]
    exact (Squares.single_lt _ _ _ _ _ _).trans (by decide)
  have hx : Family.Sees G (twoRoots (v 0) (v 1)) (v 4) (left4 w) := by
    intro i
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact hv.self_column 0
    · exact hv.self_column 1
  simp only [vec, h.p1, h.p2, h.p3, h.p4, value, Gram.value]
  exact (u.term.eval (c := c) (by decide) hi hz hx he h.t4).mul _ _ hz

theorem mean {V : Type} [Fintype V] {G : Graph V} {p : Law V} (a b : V) {w : ℕ}
    (hc : c.Context G p) (hv : Matches G (twoRoots a b) (edge w))
    (h : u.term.check w = true) :
    0 ≤ p.avg fun d ↦ p.avg fun e ↦ p.avg fun x ↦ p.avg (u.value c G a b d e x) := by
  let f := fun d ↦ G.digit a d + 3*G.digit b d
  have hf (d : V) : f d < u.gram.val.n := by
    rw [u.gram.property.2]
    unfold f
    have := G.digit_lt a d
    have := G.digit_lt b d
    omega
  unfold value
  simp only [Law.avg_mul, Law.avg_mul_right]
  exact mul_nonneg (u.gram.property.1.square p f hf) (u.term.positive hc hv h)

variable (data : ℕ → List SquareTangent)

noncomputable def part : Part where
  vec w := Vec.sum (data (field w 0)) fun u ↦ u.vec c w
  test w := (data (field w 0)).all fun u ↦ u.term.check w
  score G a b d e x y := ((data (G.digit a b)).map fun u ↦ u.value c G a b d e x y).sum

theorem correct : (part c data).Correct := by
  intro V G v w hv _ y z hz hy
  have he : field w 0 = G.digit (v 0) (v 1) := hv.entry 0 1 (by decide)
  simp only [part, he]
  exact Vec.sum_eval hz (fun u _ ↦ u.eval c hv hz hy)

theorem positive : (part c data).Positive c := by
  intro V fv G p hc ht
  apply p.avg_nonneg
  intro a
  apply p.avg_nonneg
  intro b
  obtain ⟨ok, hv⟩ := ht a b a a a
  have h := hv.take (by decide : 2 ≤ 5)
  rw [take_two] at h
  have he : field (G.five a b a a a) 0 = G.digit a b := hv.entry 0 1 (by decide)
  simp only [part, he, List.all_eq_true] at ok
  apply p.avg4_list (f := fun u : SquareTangent ↦ u.value c G a b)
  intro u hu
  exact u.mean c a b hc h (ok u hu)

end SquareTangent
end DirectedTriangle
