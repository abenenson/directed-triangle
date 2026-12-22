module
public import DirectedTriangle.Nested

/-! # Integers for the two predictor rules -/

@[expose] public section
namespace DirectedTriangle
open Census

structure Predictor where
  weight : ℕ
  outer : Family 4
  gate : Gate
  coefficients : ℕ
  inner : ℕ → Inner

namespace Predictor
variable (u : Predictor)

def limit := 2^25-1
def packed := u.coefficients &&& (limit * Lanes.ones radix 81)
def coeff (i : ℕ) := Gram.read u.packed i
def repeated : Vec := ⟨project 81 3 1 0 u.packed, 0, limit⟩

theorem packed_bound : Lanes.Fits radix 81 u.packed limit := by
  intro i hi
  rw [packed, Lanes.get_and, Lanes.get_const (by decide) hi (by decide)]
  exact Nat.and_le_right

theorem repeated_eval {z : ℕ} (hz : z < 243) : u.repeated.Eval z (u.coeff (z%81)) := by
  intro _
  have e (j : ℕ) (hj : j < 243) : Lanes.get radix (project 81 3 1 0 u.packed) j =
      Lanes.get radix u.packed (j%81) := by
    rw [get_project (show j < 81*3*1 from hj)]
    have hd : j / (81*3) = 0 := Nat.div_eq_of_lt hj
    rw [hd, zero_mul, zero_add, zero_add]
  refine ⟨fun i hi ↦ ?_, by simp [repeated, Lanes.Fits, Lanes.get, limit], ?_⟩
  · rw [repeated, e i hi]
    exact u.packed_bound _ (Nat.mod_lt _ (by decide))
  · rw [repeated, e z hz]
    simp only [coeff, Gram.read_eq, Gram.width, radix, Lanes.get,
      Nat.zero_div, Nat.zero_mod, Nat.cast_zero, sub_zero]

def test (c : Stage) (w : ℕ) :=
  let i := left4 w
  u.coeff i == 0 || (u.gate.allows c i && (u.inner i).check u.outer w)

def factor (i : ℕ) :=
  match u.gate with
  | .mean => u.repeated
  | _ => Vec.scale (u.coeff i) Vec.unit

def vec (c : Stage) (i : ℕ) :=
  let h := c.hole (u.gate.rho c) u.outer i
  bif u.coeff i == 0 then h
  else h.add (c.pay (u.coeff i) (u.inner i).F.outside (u.factor i))

variable {V : Type} (G : Graph V) (a b d e : V)

noncomputable def idx (x : V) := Squares.singleIndex G a b d e x
noncomputable def amount (x : V) := u.coeff (idx G a b d e x)
noncomputable def outside (x : V) :=
  (u.inner (idx G a b d e x)).F.upset.outside (tuple5 a b d e x) G

noncomputable def second (x y : V) :=
  match u.gate with
  | .mean => u.amount G a b d e y
  | _ => u.amount G a b d e x

noncomputable def value (c : Stage) (x y : V) :=
  (scale : ℝ) * (c.holeValue (u.gate.rho c) G (u.outer.upset.inside (fourRoots a b d e) G) x y +
    c.payValue (u.amount G a b d e x) (u.outside G a b d e x y) (u.second G a b d e x y))

variable {G} {w z : ℕ} {v : Fin 5 → V} {y : V}

theorem idx_eq (hz : z < 243) (hy : Column G v y z) :
    z%81 = idx G (v 0) (v 1) (v 2) (v 3) y := by
  have e := last4 z
  have h : z / (81*3) = 0 := Nat.div_eq_of_lt hz
  have hc (i : ℕ) (hi : i < 5) : trit z i = G.digit (v ⟨i,hi⟩) y := hy.entry ⟨i,hi⟩
  rw [h, zero_mul, zero_add, add_zero, hc 0 (by decide), hc 1 (by decide),
    hc 2 (by decide), hc 3 (by decide)] at e
  exact e

theorem factor_eval (hz : z < 243) (hy : Column G v y z) :
    (u.factor (idx G (v 0) (v 1) (v 2) (v 3) (v 4))).Eval z
      (u.second G (v 0) (v 1) (v 2) (v 3) (v 4) y) := by
  unfold factor second
  cases u.gate with
  | mean =>
    have h := u.repeated_eval hz
    rw [idx_eq hz hy] at h
    exact h
  | _ => simpa only [amount, mul_one] using
      (Vec.eval_unit hz).scale (u.amount G (v 0) (v 1) (v 2) (v 3) (v 4)) hz

theorem eval (c : Stage) (hv : Matches G v (edge w)) (hz : z < 243) (hy : Column G v y z) :
    (u.vec c (left4 w)).Eval z (u.value G (v 0) (v 1) (v 2) (v 3) c (v 4) y) := by
  have he := hy.take (by decide : 4 ≤ 5)
  rw [take_four] at he
  have hi : left4 w < 243 := by
    rw [hv.left]
    exact (Squares.single_lt _ _ _ _ _ _).trans (by decide)
  have hh := c.hole_eval u.outer (u.gate.rho c) (by decide) hi hz hv.self_column he
    (show trit z 4 = G.digit (v 4) y from hy.entry 4)
  have eq : left4 w = idx G (v 0) (v 1) (v 2) (v 3) (v 4) := hv.left
  rw [eq] at hh ⊢
  simp only [vec, value, amount]
  by_cases h' : u.coeff (idx G (v 0) (v 1) (v 2) (v 3) (v 4)) = 0
  · rw [h']
    simp only [beq_self_eq_true, Bool.cond_true]
    simp only [Stage.payValue, realR, Nat.cast_zero, zero_div, zero_mul, add_zero]
    exact hh
  · simp only [beq_eq_false_iff_ne.mpr h', Bool.cond_false, mul_add]
    refine hh.add (c.pay_eval _ _ hz ?_ (u.factor_eval hz hy)) hz
    unfold outside
    rw [Singles.tuple_id]
    exact Family.outside_eval _ (by decide) hz hy

end Predictor
end DirectedTriangle
