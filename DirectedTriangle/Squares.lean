module
public import DirectedTriangle.Coordinates

/-! # The three unconditional square families

The choice of a matrix may depend on the fixed roots. Its two
coordinates use disjoint sets of fresh positions.
-/

@[expose] public section
namespace DirectedTriangle
open Census

/-- Fill an unused root pattern with the zero matrix. -/
def emptyGram (n : ℕ) : {g : Gram // g.Valid ∧ g.n = n} :=
  ⟨⟨n, 0, fun _ ↦ 0, fun _ ↦ Gram.bias * Lanes.ones Gram.width n⟩, by
    constructor
    · constructor
      · exact Nat.zero_le _
      · intro k hk
        exact (Nat.not_lt_zero _ hk).elim
      · intro i _ j hj
        change Lanes.get Gram.width (Gram.bias * Lanes.ones Gram.width n) j ≤ Gram.matMask
        rw [Lanes.get_const (by decide) hj (by decide)]
        decide
      · intro i _
        simp [Gram.debit, Gram.credit, Gram.dot, Gram.singleSum, Gram.vectorSum, Lanes.accum]
    · rfl⟩

structure Squares where
  free : Gram
  two : ℕ → Gram
  four : ℕ → Gram

namespace Squares
variable (s : Squares)

structure Valid : Prop where
  free : s.free.Valid
  free_n : s.free.n = 27
  two : ∀ i, (s.two i).Valid
  two_n : ∀ i, (s.two i).n = 243
  four : ∀ i, (s.four i).Valid
  four_n : ∀ i, (s.four i).n = 81

def vec (w : ℕ) : Vec :=
  (gramSlice s.free (left0 w) 1 27 9 (9*field w 9)).add
    ((gramSlice (s.two (field w 0)) (left2 w) 9 9 3 (27*field w 6 + 81*field w 7)).add
    (gramSlice (s.four (root4 w)) (left4 w) 81 3 1 0))

noncomputable section
variable {V : Type} (G : Graph V)

def tripleIndex (a b c : V) := tri (G.digit a c) (G.digit b c) (G.digit a b)

def pairIndex (a b c d : V) :=
  quad (G.digit a d) (G.digit b d) (G.digit c d) (G.digit a c) (G.digit b c)

def singleIndex (a b c d x : V) :=
  col4 (G.digit a x) (G.digit b x) (G.digit c x) (G.digit d x)

def fourIndex (a b c d : V) :=
  sig4 (G.digit a b) (G.digit a c) (G.digit b c) (G.digit a d) (G.digit b d) (G.digit c d)

theorem triple_lt (a b c : V) : tripleIndex G a b c < 27 := by
  unfold tripleIndex tri
  have := G.digit_lt a c
  have := G.digit_lt b c
  have := G.digit_lt a b
  omega

theorem pair_lt (a b c d : V) : pairIndex G a b c d < 243 := by
  unfold pairIndex quad
  have := G.digit_lt a d
  have := G.digit_lt b d
  have := G.digit_lt c d
  have := G.digit_lt a c
  have := G.digit_lt b c
  omega

theorem single_lt (a b c d x : V) : singleIndex G a b c d x < 81 := by
  unfold singleIndex col4
  have := G.digit_lt a x
  have := G.digit_lt b x
  have := G.digit_lt c x
  have := G.digit_lt d x
  omega

def score : Score V := fun a b c d x y ↦
  s.free.value (tripleIndex G a b c) (tripleIndex G d x y) +
    ((s.two (G.digit a b)).value (pairIndex G a b c d) (pairIndex G a b x y) +
    (s.four (fourIndex G a b c d)).value (singleIndex G a b c d x) (singleIndex G a b c d y))

variable {s}

theorem Valid.mean [Fintype V] (hs : s.Valid) (p : Law V) :
    0 ≤ (s.score G).mean p := by
  unfold Score.mean score
  simp only [Law.avg_add]
  refine add_nonneg ?_ (add_nonneg ?_ ?_)
  · have h := hs.free.square p.triple
      (fun x ↦ tripleIndex G x.1 x.2.1 x.2.2)
      (fun _ ↦ by rw [hs.free_n]; apply triple_lt)
    simpa only [Law.triple_avg] using h
  · apply p.avg_nonneg
    intro a
    apply p.avg_nonneg
    intro b
    have h := (hs.two (G.digit a b)).square p.pair (fun x ↦ pairIndex G a b x.1 x.2)
      (fun _ ↦ by rw [hs.two_n]; apply pair_lt)
    simpa only [Law.pair_avg] using h
  · exact p.avg_nonneg fun a ↦ p.avg_nonneg fun b ↦ p.avg_nonneg fun c ↦ p.avg_nonneg fun d ↦
      (hs.four _).square p (singleIndex G a b c d) (fun _ ↦ by rw [hs.four_n]; apply single_lt)

variable {G} {w z : ℕ} {v : Fin 5 → V} {y : V}

theorem Valid.eval (hs : s.Valid) (h : Reading G v y w z) (hz : z < 243) :
    (s.vec w).Eval z (s.score G (v 0) (v 1) (v 2) (v 3) (v 4) y) := by
  simp only [vec, left0, left2, left4, root4_eq, h.p0, h.p1, h.p2, h.p3, h.p4, h.p5, h.p6, h.p7,
    h.p8, h.p9, score, tripleIndex, pairIndex, singleIndex, fourIndex]
  refine Vec.Eval.add ?_ (Vec.Eval.add ?_ ?_ hz) hz
  · have e : 9 * G.digit (v 3) (v 4) + z / (1*27)*1 + z%1 =
        tri (G.digit (v 3) y) (G.digit (v 4) y) (G.digit (v 3) (v 4)) := by
      rw [add_assoc, last0, h.t3, h.t4, Nat.div_eq_of_lt hz]
      unfold tri
      omega
    rw [← e]
    apply slice_eval hs.free _ rfl _ hz
    · rw [hs.free_n]; apply triple_lt
    · rw [hs.free_n]; have := G.digit_lt (v 3) (v 4); omega
  · have e : 27 * G.digit (v 0) (v 4) + 81 * G.digit (v 1) (v 4) +
        z / (9*9)*9 + z%9 =
        quad (G.digit (v 0) y) (G.digit (v 1) y) (G.digit (v 4) y)
          (G.digit (v 0) (v 4)) (G.digit (v 1) (v 4)) := by
      rw [add_assoc _ (z / (9*9)*9), last2, h.t0, h.t1, h.t4, Nat.div_eq_of_lt hz]
      unfold quad
      omega
    rw [← e]
    apply slice_eval (hs.two _) _ rfl _ hz
    · rw [hs.two_n]; apply pair_lt
    · rw [hs.two_n]; have := G.digit_lt (v 0) (v 4); have := G.digit_lt (v 1) (v 4); omega
  · have e : 0 + z / (81*3)*81 + z%81 =
        col4 (G.digit (v 0) y) (G.digit (v 1) y) (G.digit (v 2) y) (G.digit (v 3) y) := by
      rw [zero_add, last4, h.t0, h.t1, h.t2, h.t3, Nat.div_eq_of_lt hz, zero_mul, add_zero]
    rw [← e]
    apply slice_eval (hs.four _) _ rfl _ hz
    · rw [hs.four_n]; apply single_lt
    · rw [hs.four_n]

end
end Squares
end DirectedTriangle
