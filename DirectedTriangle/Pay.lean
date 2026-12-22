module
public import DirectedTriangle.Conditional

/-! # Exact scaling for hole and predictor terms

The predictor unit is 1/21000000, covering all rational tangents.
The common scale clears the degree, hole and square denominators.
-/

@[expose] public section
namespace DirectedTriangle
open Census Event
open scoped Classical

def unitR : ℕ := 21000000
noncomputable def realR (r : ℕ) : ℝ := (r:ℝ) / unitR

theorem realR_nonneg (r : ℕ) : 0 ≤ realR r := by unfold realR; positivity

def truth (a z : ℕ) := Gram.read a z == Event.full

theorem Event.At.truth_iff {a z : ℕ} {P : Prop} (h : At a z P) :
    truth a z = true ↔ P := by
  unfold At at h
  rw [truth, beq_iff_eq, Gram.read_eq, show Gram.width = radix from rfl, h]
  by_cases hp : P <;> simp [hp, show (0:ℕ) ≠ full by decide]

def toggle (b : Bool) := bif b then Vec.unit else Vec.zero

theorem toggle_eval {b : Bool} {P : Prop} {z : ℕ} (h : b = true ↔ P) (hz : z < 243) :
    (toggle b).Eval z (ind P) := by
  rw [← h]
  cases b
  · simpa [ind, toggle] using Vec.eval_zero z
  · simpa [ind, toggle] using Vec.eval_unit hz

variable {V : Type} {G : Graph V} {x y : V} {i z n : ℕ} {v : Fin n → V}

theorem no_arc_at (hz : z < 243) (h : trit z 4 = G.digit x y) :
    At (stripe 4 0) z (¬ G.arc x y ∧ ¬ G.arc y x) := by
  apply (stripe_ok (by decide : 4 < 5) (by decide : 0 < 3) hz).congr
  rw [h]
  unfold Graph.digit
  split_ifs <;> simp_all

namespace Stage

variable (c : Stage)

/-- Both draws must belong to the inside set U, with neither arc present. -/
def hole (rho : ℕ) (F : Family n) (i : ℕ) :=
  bif truth F.inside i then
    Vec.scale (4410*c.alpha*rho) (bit (F.inside &&& stripe 4 0))
  else Vec.zero

/-- The outside indicator and the second factor may use either column. -/
def pay (r : ℕ) (outside factor : Vec) :=
  Vec.scale r (((Vec.scale 42000000000000 outside).sub (Vec.scale (42*c.degree) Vec.unit)).add
    (Vec.scale 1000000 factor))

noncomputable def holeValue (rho : ℕ) (G : Graph V) (U : V → Prop) (x y : V) :=
  (rho : ℝ)/10^12 * c.α * ind (U x ∧ U y ∧ ¬G.arc x y ∧ ¬G.arc y x)

noncomputable def payValue (r : ℕ) (outside : Prop) (u : ℕ) :=
  realR r * (2 * (ind outside - c.t) + realR u)

theorem hole_eval (F : Family n) (rho : ℕ) (hn : n ≤ 5) (hi : i < 243) (hz : z < 243)
    (hx : Family.Sees G v x i) (hy : Family.Sees G v y z) (h : trit z 4 = G.digit x y) :
    (c.hole rho F i).Eval z (scale * c.holeValue rho G (F.upset.inside v G) x y) := by
  have ht := (F.inside_at hn hi hx).truth_iff
  have he := ((F.inside_at hn hz hy).inter (no_arc_at hz h)).eval hz
  unfold hole holeValue
  cases b : truth F.inside i with
  | false =>
    have ha : ¬ F.upset.inside v G x := fun e ↦ by simp [b] at ht; exact ht e
    simpa [ha, ind] using Vec.eval_zero z
  | true =>
    rw [and_iff_right (ht.mp b)]
    change (Vec.scale _ _).Eval _ _
    convert he.scale (4410*c.alpha*rho) hz using 1
    unfold scale α
    push_cast
    ring

theorem pay_eval {a b : Vec} {P : Prop} (r u : ℕ)
    (hz : z < 243) (ha : a.Eval z (ind P)) (hb : b.Eval z u) :
    (c.pay r a b).Eval z (scale * c.payValue r P u) := by
  have h := (((ha.scale 42000000000000 hz).sub ((Vec.eval_unit hz).scale (42*c.degree) hz)
    hz).add (hb.scale 1000000 hz) hz).scale r hz
  unfold pay
  convert h using 1
  unfold payValue realR unitR scale t
  push_cast
  ring

end Stage

namespace Family
variable (F : Family n)

def outsideAt (i : ℕ) := truth F.envelope i && !truth F.inside i

theorem outsideAt_iff (hn : n ≤ 5) (hi : i < 243) (hx : Sees G v x i) :
    F.outsideAt i = true ↔ F.upset.outside v G x := by
  simp [outsideAt, (F.envelope_at hn hi hx).truth_iff,
    (F.inside_at hn hi hx).truth_iff, Upset.outside, Bool.eq_false_iff]

end Family
end DirectedTriangle
