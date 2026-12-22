module
public import DirectedTriangle.Roots

/-! # Conditional squares multiplying a last-column test

The two flags share their roots. The final column has a fresh draw
and its test uses only the roots.
-/

@[expose] public section
namespace DirectedTriangle
open Census Squares

/-- A certified matrix of a prescribed size. -/
abbrev MatrixBlock (n : ℕ) := {g : Gram // g.Valid ∧ g.n = n}

inductive LinearTest (n : ℕ)
  | degree (i : Fin n)
  | localRule (F : Family n) (witness : Fin n)

namespace LinearTest
variable {n : ℕ} {V : Type}

def check (w : ℕ) : LinearTest n → Bool
  | .degree _ => true
  | .localRule F i => F.witness w i

def vec (c : Stage) : LinearTest n → Vec
  | .degree i => c.arc i
  | .localRule F _ => c.linearVec F

noncomputable def value (c : Stage) (G : Graph V) (v : Fin n → V) :
    LinearTest n → V → ℝ
  | .degree i => c.arcValue G (v i)
  | .localRule F _ => c.linearValue G F v

variable {c : Stage} {G : Graph V} {v : Fin n → V} {y : V} {z w : ℕ}

theorem eval (t : LinearTest n) (hn : n ≤ 5) (hz : z < 243) (h : Family.Sees G v y z) :
    (t.vec c).Eval z (t.value c G v y) := by
  cases t with
  | degree i => exact c.arc_eval hn hz h i
  | localRule F _ => exact c.linear_eval F hn hz h

theorem positive [Fintype V] {p : Law V} (hc : c.Context G p) (t : LinearTest n)
    (hv : Matches G v (edge w)) (ht : t.check w = true) : 0 ≤ p.avg (t.value c G v) := by
  cases t with
  | degree i => exact hc.arc_floor _
  | localRule F i => exact hc.linear_mean (Family.witnessed hv ht)

end LinearTest

structure ProductTest (n : ℕ) where
  gram : MatrixBlock 27
  test : LinearTest n

namespace ProductTest
variable {n : ℕ} (u : ProductTest n) (c : Stage)

def vec (i j : ℕ) :=
  Vec.mul (Gram.read (u.gram.val.mat i) j) Gram.bias (u.test.vec c)

noncomputable def value {V : Type} (G : Graph V) (v : Fin n → V) (i j : ℕ) (y : V) :=
  u.gram.val.value i j * u.test.value c G v y

variable {V : Type} {G : Graph V} {v : Fin n → V} {y : V} {z w : ℕ}

theorem eval (i j : ℕ) (hn : n ≤ 5) (hz : z < 243) (h : Family.Sees G v y z) :
    (u.vec c i j).Eval z (u.value c G v i j y) :=
  (u.test.eval hn hz h).mul _ _ hz

variable {c} [Fintype V]

theorem positive {p : Law V} (hc : c.Context G p)
    (hv : Matches G v (edge w)) (ht : u.test.check w = true)
    {W : Type} [Fintype W] (q : Law W) (f : W → ℕ) (hf : ∀ x, f x < 27) :
    0 ≤ q.avg fun x ↦ q.avg fun x' ↦ p.avg (u.value c G v (f x) (f x')) := by
  unfold value
  simp only [Law.avg_mul, Law.avg_mul_right]
  exact mul_nonneg (u.gram.property.1.square q f (u.gram.property.2.symm ▸ hf))
    (u.test.positive hc hv ht)

end ProductTest

/-- One-root product, using two independent pairs after the root. -/
noncomputable def onePart (c : Stage) (u : ProductTest 1) : Part where
  vec w := u.vec c (left0 w) (tri (field w 6) (field w 9) (field w 3))
  test w := u.test.check w
  score G a b t d x := u.value c G (oneRoot a) (tripleIndex G a b t) (tripleIndex G a d x)

theorem one_correct (c : Stage) (u : ProductTest 1) : (onePart c u).Correct := by
  intro V G v w hv _ y z hz hy
  have h := reading hv hy
  have he := hy.take (by decide : 1 ≤ 5)
  rw [take_one] at he
  simp only [onePart, left0, tripleIndex, h.p0, h.p1, h.p2, h.p3, h.p6, h.p9]
  exact u.eval _ _ _ (by decide) hz he

theorem one_positive (c : Stage) (u : ProductTest 1) : (onePart c u).Positive c := by
  intro V fv G p hc ht
  apply p.avg_nonneg
  intro a
  obtain ⟨ok, hv⟩ := ht a a a a a
  have h := hv.take (by decide : 1 ≤ 5)
  rw [take_one] at h
  have e := u.positive hc h ok p.pair (fun x ↦ tripleIndex G a x.1 x.2)
    (fun _ ↦ triple_lt _ _ _ _)
  simp only [Law.pair_avg] at e
  exact e

def col3 (w : ℕ) (k : ℕ) := tri (field w k) (field w (k+1)) (field w (k+2))

noncomputable def threePart (c : Stage) (data : ℕ → List (ProductTest 3)) : Part where
  vec w := Vec.sum (data (root3 w)) fun u ↦ u.vec c (col3 w 3) (col3 w 6)
  test w := (data (root3 w)).all fun u ↦ u.test.check w
  score G a b t d x y := ((data (G.three a b t)).map fun u ↦
    u.value c G (threeRoots a b t) (tripleIndex' G a b t d) (tripleIndex' G a b t x) y).sum
where
  tripleIndex' {V : Type} (G : Graph V) (a b t x : V) :=
    tri (G.digit a x) (G.digit b x) (G.digit t x)

theorem three_correct (c : Stage) (data : ℕ → List (ProductTest 3)) :
    (threePart c data).Correct := by
  intro V G v w hv _ y z hz hy
  have h := reading hv hy
  have he := hy.take (by decide : 3 ≤ 5)
  rw [take_three] at he
  simp only [threePart, hv.three, col3, threePart.tripleIndex', show 3+1 = 4 by decide,
    show 3+2 = 5 by decide, show 6+1 = 7 by decide, show 6+2 = 8 by decide,
    h.p3, h.p4, h.p5, h.p6, h.p7, h.p8]
  apply Vec.sum_eval hz
  intro u _
  exact u.eval _ _ _ (by decide) hz he

theorem three_positive (c : Stage) (data : ℕ → List (ProductTest 3)) :
    (threePart c data).Positive c := by
  intro V fv G p hc ht
  apply p.avg_nonneg
  intro a
  apply p.avg_nonneg
  intro b
  apply p.avg_nonneg
  intro t
  obtain ⟨ok, hv⟩ := ht a b t a a
  have h := hv.take (by decide : 3 ≤ 5)
  rw [take_three] at h
  have e : root3 (G.five a b t a a) = G.three a b t := hv.three
  simp only [threePart, e, List.all_eq_true] at ok
  let f := threePart.tripleIndex' G a b t
  apply p.avg3_list (f := fun u : ProductTest 3 ↦
    fun d x ↦ u.value c G (threeRoots a b t) (f d) (f x))
  intro u hu
  apply u.positive hc h (ok u hu) p f
  intro x
  unfold f threePart.tripleIndex' tri
  have := G.digit_lt a x
  have := G.digit_lt b x
  have := G.digit_lt t x
  omega

end DirectedTriangle
