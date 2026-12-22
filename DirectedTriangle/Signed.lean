module
public import DirectedTriangle.Cascade

/-! # Signed packed scores

A row consists of two nonnegative vectors with a common digit bound.
The bound is checked once at the top. It bounds every operand as well.
-/

@[expose] public section
namespace DirectedTriangle
open Lanes
open Census (radix rowBias rowLimit)

/-- Positive and negative parts, with an upper bound on every digit. -/
structure Vec where
  plus : ℕ
  minus : ℕ
  cap : ℕ

namespace Vec

def zero : Vec := ⟨0, 0, 0⟩
def unit : Vec := ⟨ones radix 243, 0, 1⟩
def add (p q : Vec) : Vec := ⟨p.plus + q.plus, p.minus + q.minus, p.cap + q.cap⟩
def neg (p : Vec) : Vec := ⟨p.minus, p.plus, p.cap⟩
def sub (p q : Vec) : Vec := add p q.neg
def scale (a : ℕ) (p : Vec) : Vec := ⟨a*p.plus, a*p.minus, (a+1)*p.cap⟩
def mul (a b : ℕ) (p : Vec) : Vec :=
  bif Nat.ble b a then scale (a-b) p else scale (b-a) p.neg

/-- A digit identity with all the bounds needed for subsequent arithmetic. -/
def Eval (p : Vec) (i : ℕ) (x : ℝ) : Prop :=
  p.cap < base radix →
    Fits radix 243 p.plus p.cap ∧ Fits radix 243 p.minus p.cap ∧
    (get radix p.plus i : ℝ) - get radix p.minus i = x

variable {p q : Vec} {i : ℕ} {x y : ℝ}

theorem eval_zero (i : ℕ) : Eval zero i 0 := by simp [Eval, zero, Fits, Lanes.get]

theorem eval_unit (hi : i < 243) : Eval unit i 1 := by
  intro _
  refine ⟨fun j hj ↦ (get_ones (by decide : 0 < radix) hj).le,
    by simp [Fits, unit, Lanes.get], ?_⟩
  rw [unit, get_ones (by decide) hi]
  simp [Lanes.get]

theorem Eval.neg (h : p.Eval i x) : p.neg.Eval i (-x) := by
  intro hc
  obtain ⟨a,b,e⟩ := h hc
  exact ⟨b, a, by rw [Vec.neg, ← e]; simp⟩

theorem Eval.add (h : p.Eval i x) (g : q.Eval i y) (hi : i < 243) :
    (p.add q).Eval i (x+y) := by
  intro hc
  change p.cap + q.cap < base radix at hc
  obtain ⟨a,b,e⟩ := h (by omega)
  obtain ⟨c,d,f⟩ := g (by omega)
  refine ⟨a.add c hc, b.add d hc, ?_⟩
  simp only [Vec.add, get_add a c hc hi, get_add b d hc hi, Nat.cast_add, ← e, ← f]
  ring

theorem Eval.sub (h : p.Eval i x) (g : q.Eval i y) (hi : i < 243) :
    (p.sub q).Eval i (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg hi

theorem Eval.scale (a : ℕ) (h : p.Eval i x) (hi : i < 243) :
    (Vec.scale a p).Eval i (a*x) := by
  intro hc
  change (a+1)*p.cap < base radix at hc
  rw [Nat.succ_mul] at hc
  have he : a*p.cap < base radix := by omega
  obtain ⟨b,c,e⟩ := h (by omega)
  refine ⟨fun j hj ↦ ((b.scale he) j hj).trans (by simp [Vec.scale, Nat.succ_mul]),
    fun j hj ↦ ((c.scale he) j hj).trans (by simp [Vec.scale, Nat.succ_mul]), ?_⟩
  simp only [Vec.scale, get_scale b he hi, get_scale c he hi, Nat.cast_mul, ← e, mul_sub]

theorem Eval.mul (a b : ℕ) (h : p.Eval i x) (hi : i < 243) :
    (Vec.mul a b p).Eval i (((a:ℝ)-b)*x) := by
  unfold Vec.mul
  by_cases hab : b ≤ a
  · rw [show Nat.ble b a = true from Nat.ble_eq.mpr hab]
    simpa [Nat.cast_sub hab] using h.scale (a-b) hi
  · have ha : a ≤ b := by omega
    have he : Nat.ble b a = false := Bool.eq_false_iff.mpr (fun e ↦ hab (Nat.ble_eq.mp e))
    rw [he, show ((a:ℝ)-b)*x = ((↑(b-a):ℝ))*(-x) by rw [Nat.cast_sub ha]; ring]
    exact h.neg.scale (b-a) hi

/-- Translate signed scores into the common offset used at each prefix. -/
def offset (p : Vec) := p.plus + rowBias * ones radix 243 - p.minus

def safe (p : Vec) : Bool :=
  p.cap < 2^190 && p.offset + p.minus == p.plus + rowBias * ones radix 243 &&
    (p.offset &&& (rowLimit * ones radix 243)) == p.offset

theorem Eval.offset_eq (h : p.Eval i x) (hi : i < 243) (hs : p.safe = true) :
    (get radix p.offset i : ℝ) - rowBias = x := by
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  have a := hs.1.1
  obtain ⟨hp,hn,he⟩ := h (by unfold base radix; omega)
  have ho : Fits radix 243 p.offset rowLimit := fits_of_mask (by decide) (by decide) hs.2
  have hl : rowLimit + p.cap < base radix := by unfold rowLimit base radix; omega
  have hr : p.cap + rowBias < base radix := by unfold rowBias base radix; omega
  have e := congrArg (fun v ↦ get radix v i) hs.1.2
  have hw : 0 < radix := by decide
  have hb : rowBias < base radix := by decide
  simp only [get_add ho hn hl hi, get_add hp (fits_const hw hb) hr hi, get_const hw hi hb] at e
  have e' := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast at e'
  linarith

end Vec
end DirectedTriangle
