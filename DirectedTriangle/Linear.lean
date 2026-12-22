module
public import DirectedTriangle.Stage

/-! # Single-column degree and local rules

The signed degree rule is for exact regularity. Linear neighborhood
weights are always nonnegative. All root positions used in a witness
are checked against the incidence word of those roots.
-/

@[expose] public section
namespace DirectedTriangle
open Census Event

namespace Family

variable {n : ℕ} {V : Type} {G : Graph V} {v : Fin n → V} {w : ℕ}

/-- Verify a specified witness against the root word. -/
def witness (F : Family n) (w : ℕ) (j : Fin n) :=
  F.any fun s ↦ s.all fun i ↦ i == j || edge w i j

theorem witnessed {F : Family n} (h : Matches G v (edge w)) {j : Fin n}
    (hw : F.witness w j = true) : F.upset.Witness v G := by
  simp only [witness, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
  obtain ⟨s, hs, e⟩ := hw
  exact ⟨j, s, hs, fun i hi ↦ (e i hi).imp_right (h i j).mp⟩

def common (F : Family n) (j : Fin n) := F.all fun s ↦ s.contains j

theorem required {F : Family n} {j : Fin n} (h : F.common j = true) :
    ∀ A, F.upset.hit A → j ∈ A := by
  simp only [common, List.all_eq_true, List.contains_iff_mem] at h
  rintro A ⟨s,hs,e⟩
  exact e j (h s hs)

end Family

namespace Stage

variable (c : Stage)

def cost := c.degree * 441000000
def baseVec (v : Vec) := (Vec.scale scale v).sub (Vec.scale c.cost Vec.unit)
def arc (i : ℕ) := c.baseVec (bit (stripe i 1))

def linearVec {n : ℕ} (F : Family n) :=
  (c.baseVec F.outside).add (Vec.scale (c.prior * 441000000) (bit F.inside))

variable {V : Type} (G : Graph V)

noncomputable def arcValue (a y : V) := (scale : ℝ) * (ind (G.arc a y) - c.t)

noncomputable def linearValue {n : ℕ} (F : Family n) (v : Fin n → V) (y : V) :=
  (scale : ℝ) * (ind (F.upset.outside v G y) + c.b * ind (F.upset.inside v G y) - c.t)

variable {G} {y : V} {z n : ℕ} {v : Fin n → V}

theorem base_eval {p : Vec} {x : ℝ} (hz : z < 243) (he : p.Eval z x) :
    (c.baseVec p).Eval z (scale * (x - c.t)) := by
  have eq : (scale : ℝ) * (x - c.t) = scale * x - c.cost * (1:ℝ) := by
    simp only [scale, cost, t, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    ring
  rw [eq]
  exact (he.scale _ hz).sub ((Vec.eval_unit hz).scale _ hz) hz

theorem arc_eval (hn : n ≤ 5) (hz : z < 243) (h : Family.Sees G v y z) (i : Fin n) :
    (c.arc i).Eval z (c.arcValue G (v i) y) :=
  c.base_eval hz (((stripe_ok (i.isLt.trans_le hn) (a := 1) (by decide) hz).congr
    (h i).1).eval hz)

theorem linear_eval (F : Family n) (hn : n ≤ 5) (hz : z < 243) (h : Family.Sees G v y z) :
    (c.linearVec F).Eval z (c.linearValue G F v y) := by
  have e := (c.base_eval hz (F.outside_eval hn hz h)).add
    (((F.inside_at hn hz h).eval hz).scale (c.prior * 441000000) hz) hz
  unfold linearVec
  convert e using 1
  unfold linearValue b scale
  push_cast
  ring

variable [Fintype V] {c} {p : Law V}

theorem Context.arc_floor (hc : c.Context G p) (a : V) :
    0 ≤ p.avg (c.arcValue G a) := by
  unfold arcValue
  rw [Law.avg_mul, Law.avg_sub, Law.avg_const]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hc.floor a))

theorem Context.arc_exact (hc : c.Context G p) (hr : c.regular = true) (a : V) :
    p.avg (c.arcValue G a) = 0 := by
  unfold arcValue
  rw [Law.avg_mul, Law.avg_sub, Law.avg_const]
  change (scale : ℝ) * (p.mass (G.arc a) - c.t) = 0
  rw [hc.exact_degree hr, sub_self, mul_zero]

theorem Context.linear_mean (hc : c.Context G p) {F : Family n} (hw : F.upset.Witness v G) :
    0 ≤ p.avg (c.linearValue G F v) := by
  unfold linearValue
  rw [Law.avg_mul, Law.avg_sub, Law.avg_const, Law.avg_add, Law.avg_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hc.linear _ _ _ hw))

end Stage

namespace Vec
variable {I : Type}

def sum (l : List I) (f : I → Vec) := l.foldr (fun i v ↦ (f i).add v) zero

theorem sum_eval {f : I → Vec} {g : I → ℝ} {z : ℕ} (hz : z < 243) {l : List I}
    (h : ∀ i ∈ l, (f i).Eval z (g i)) : (sum l f).Eval z (l.map g).sum := by
  induction l with
  | nil => exact eval_zero _
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun i hi ↦ h i (by simp [hi])) hz

end Vec

theorem Law.avg_list_nonneg {V I : Type} [Fintype V] (p : Law V)
    {l : List I} {f : I → V → ℝ} (h : ∀ i ∈ l, 0 ≤ p.avg (f i)) :
    0 ≤ p.avg (fun x ↦ (l.map fun i ↦ f i x).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Law.avg_add]
    exact add_nonneg (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi]))

end DirectedTriangle
