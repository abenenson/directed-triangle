module
public import DirectedTriangle.Pay

/-! # Fixed tangents to the missing-pair inequality -/

@[expose] public section
namespace DirectedTriangle
open Census

variable {n : ℕ} {V : Type} {G : Graph V} {c : Stage} {v : Fin n → V}
  {w z : ℕ} {x y : V}

theorem Stage.Context.deficit [Fintype V] {p : Law V} (hc : c.Context G p)
    {F : Family n} {j k : Fin n} (hv : Matches G v (edge w))
    (hw : F.witness w j = true) (hm : F.common k = true)
    {U : V → Prop} (sub : ∀ y, F.upset.inside v G y → U y) :
    c.t - p.mass (F.upset.outside v G) ≤ Real.sqrt (c.α * p.holes G U) :=
  F.upset.deficit v hc.floor (Family.witnessed hv hw) c.alpha_nonneg
    (hc.proper _ _ _ _ (Family.required hm)) sub

structure Tangent (n : ℕ) where
  F : Family n
  witness : Fin n
  common : Fin n
  r : ℕ

namespace Tangent
variable (u : Tangent n)

def check (w : ℕ) := u.F.witness w u.witness && u.F.common u.common

def vec (c : Stage) (i : ℕ) :=
  (c.hole (10^12) u.F i).add
    (c.pay u.r (toggle (u.F.outsideAt i)) (Vec.scale u.r Vec.unit))

noncomputable def value (c : Stage) (G : Graph V) (v : Fin n → V) (x y : V) :=
  (scale : ℝ) * (c.holeValue (10^12) G (u.F.upset.inside v G) x y +
    c.payValue u.r (u.F.upset.outside v G x) u.r)

theorem eval {i : ℕ} (hn : n ≤ 5) (hi : i < 243) (hz : z < 243)
    (hx : Family.Sees G v x i) (hy : Family.Sees G v y z) (h : trit z 4 = G.digit x y) :
    (u.vec c i).Eval z (u.value c G v x y) := by
  rw [value, mul_add]
  refine (c.hole_eval _ _ hn hi hz hx hy h).add
    (c.pay_eval _ _ hz (toggle_eval (u.F.outsideAt_iff hn hi hx) hz) ?_) hz
  simpa only [mul_one] using (Vec.eval_unit hz).scale u.r hz

theorem positive [Fintype V] {p : Law V} (hc : c.Context G p) (hv : Matches G v (edge w))
    (h : u.check w = true) : 0 ≤ p.avg fun x ↦ p.avg (u.value c G v x) := by
  obtain ⟨hw,hm⟩ := Bool.and_eq_true_iff.mp h
  let U := u.F.upset.inside v G
  let R := u.F.upset.outside v G
  have hd : c.t - p.mass R ≤ Real.sqrt (c.α * p.holes G U) :=
    hc.deficit hv hw hm (fun _ h ↦ h)
  have he := p.mean_predictor G U (fun _ ↦ R) (fun _ ↦ realR u.r)
    (fun _ ↦ realR_nonneg _) c.alpha_nonneg (fun _ _ ↦ hd)
  unfold value Stage.holeValue Stage.payValue
  simp only [Law.avg_mul, Law.avg_add, Law.avg_const, Law.avg_sub, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by norm_num : (10:ℝ)^12 ≠ 0), one_mul]
  simp only [Law.avg_mul, Law.avg_add, Law.avg_const, Law.avg_sub] at he
  exact mul_nonneg (Nat.cast_nonneg _) he

end Tangent

structure Fixed where
  weight : ℕ
  term : Tangent 4

namespace Fixed
variable (data : ℕ → List Fixed) (c : Stage)

noncomputable def part : Part where
  vec w := Vec.sum (data (root4 w)) fun u ↦ Vec.scale u.weight (u.term.vec c (left4 w))
  test w := (data (root4 w)).all fun u ↦ u.term.check w
  score G a b d e x y := ((data (Squares.fourIndex G a b d e)).map fun u ↦
    (u.weight : ℝ) * u.term.value c G (fourRoots a b d e) x y).sum

theorem correct : (part data c).Correct := by
  intro V G v w hv _ y z hz hy
  have he := hy.take (by decide : 4 ≤ 5)
  rw [take_four] at he
  have hi : left4 w < 243 := by
    rw [hv.left]
    exact (Squares.single_lt _ _ _ _ _ _).trans (by decide)
  simp only [part, hv.four]
  apply Vec.sum_eval hz
  intro u _
  have h : trit z 4 = G.digit (v 4) y := hy.entry 4
  exact (u.term.eval (c := c) (by decide) hi hz hv.self_column he h).scale _ hz

theorem positive : (part data c).Positive c := by
  intro V fv G p hc ht
  apply p.avg_nonneg
  intro a
  apply p.avg_nonneg
  intro b
  apply p.avg_nonneg
  intro d
  apply p.avg_nonneg
  intro e
  obtain ⟨ok, hv⟩ := ht a b d e a
  have h := hv.take (by decide : 4 ≤ 5)
  rw [take_four] at h
  have he : root4 (G.five a b d e a) = Squares.fourIndex G a b d e := hv.four
  simp only [part, he, List.all_eq_true] at ok
  apply p.avg2_list (f := fun u : Fixed ↦ fun x y ↦
    u.weight * u.term.value c G (fourRoots a b d e) x y)
  intro u hu
  simp only [Law.avg_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (u.term.positive hc h (ok u hu))

end Fixed
end DirectedTriangle
