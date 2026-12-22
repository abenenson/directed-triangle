module
public import DirectedTriangle.PredictorMean

/-! # Nested predictors under bounds for every vertex set

A common root would force the inner neighborhood to be proper. At the
density step we already have both estimates for every set, so the witness
and nesting checks suffice.
-/

@[expose] public section
noncomputable section
namespace DirectedTriangle.Predictor
open Census

variable {V : Type} [Fintype V] {G : Graph V} {p : Law V} {c : Stage}
  {a b d e : V} (u : Predictor)

def wideTest (c : Stage) (w : ℕ) :=
  let i := left4 w
  let f := u.inner i
  u.coeff i == 0 || (u.gate.allows c i && (f.F.witness w f.witness && f.nested u.outer))

theorem wideControl (hc : c.Context G p) (bounds : ∀ U, p.Bounds G U c.b c.α) (x : V)
    (hv : Matches G (tuple5 a b d e x) (edge (G.five a b d e x)))
    (ht : u.wideTest c (G.five a b d e x) = true) (hr : 0 < realR (u.amount G a b d e x)) :
    u.gate.event c G (fourRoots a b d e) x ∧
    c.t - p.mass (u.outside G a b d e x) ≤
      Real.sqrt (c.α * p.holes G (u.outer.upset.inside (fourRoots a b d e) G)) := by
  have he : left4 (G.five a b d e x) = idx G a b d e x := hv.left
  have hn : u.amount G a b d e x ≠ 0 := by
    intro h
    rw [h] at hr
    simp [realR] at hr
  simp only [wideTest, he, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at ht
  obtain ⟨ha,hi⟩ := ht.resolve_left hn
  rw [← he] at ha
  refine ⟨u.gate.event_of hv.self_column ha, ?_⟩
  let f := u.inner (idx G a b d e x)
  exact f.F.upset.deficit _ hc.floor (Family.witnessed hv hi.1) c.alpha_nonneg
    (bounds _) (fun _ ↦ f.sub hi.2)

theorem widePositive (hc : c.Context G p) (bounds : ∀ U, p.Bounds G U c.b c.α)
    (ht : ∀ x, u.wideTest c (G.five a b d e x) = true ∧
      Matches G (tuple5 a b d e x) (edge (G.five a b d e x))) :
    0 ≤ p.avg fun x ↦ p.avg (u.value G a b d e c x) := by
  let U := u.outer.upset.inside (fourRoots a b d e) G
  let R := u.outside G a b d e
  let r (x : V) := realR (u.amount G a b d e x)
  have h (x : V) := u.wideControl hc bounds x (ht x).2 (ht x).1
  have hn (x : V) : 0 ≤ r x := realR_nonneg _
  unfold value
  simp only [Law.avg_mul]
  apply mul_nonneg (Nat.cast_nonneg _)
  by_cases hg : u.gate = Gate.mean
  · have m := p.mean_predictor G U R r hn c.alpha_nonneg (fun x hx ↦ (h x hx).2)
    simp only [Stage.holeValue, Stage.payValue, second, hg, Gate.rho, Nat.cast_pow,
      Nat.cast_ofNat, div_self (by norm_num : (10:ℝ)^12 ≠ 0), one_mul]
    exact m
  · have m := p.filtered_predictor G U _ R r hn c.alpha_nonneg
      (u.gate.probability hc (fourRoots a b d e)) h
    have hs (x y : V) : u.second G a b d e x y = u.amount G a b d e x := by
      unfold second
      cases he : u.gate <;> simp_all only [not_true_eq_false]
    simp only [Stage.holeValue, Stage.payValue, hs, Law.avg_add, Law.avg_mul,
      Law.avg_sub, Law.avg_const, mul_assoc]
    exact m

variable (data : ℕ → List Predictor) (c : Stage)

def widePart : Part :=
  { part data c with test := fun w ↦ (data (root4 w)).all fun u ↦ u.wideTest c w }

theorem wide_correct : (widePart data c).Correct := by
  intro V G v w hv _ y z hz hy
  simp only [widePart, part, hv.four]
  apply Vec.sum_eval hz
  intro u _
  exact (u.eval c hv hz hy).scale _ hz

theorem wide_part_positive (hc : c.Context G p) (bounds : ∀ U, p.Bounds G U c.b c.α)
    (ht : (widePart data c).Accepted G) : 0 ≤ ((widePart data c).score G).mean p := by
  apply p.avg_nonneg
  intro a
  apply p.avg_nonneg
  intro b
  apply p.avg_nonneg
  intro d
  apply p.avg_nonneg
  intro e
  apply p.avg2_list (f := fun u : Predictor ↦ fun x y ↦
    u.weight * u.value G a b d e c x y)
  intro u hu
  simp only [Law.avg_mul]
  apply mul_nonneg (Nat.cast_nonneg _)
  apply u.widePositive hc bounds
  intro x
  obtain ⟨ok, hv⟩ := ht a b d e x
  have he : root4 (G.five a b d e x) = Squares.fourIndex G a b d e := hv.four
  simp only [widePart, he, List.all_eq_true] at ok
  exact ⟨ok u hu, hv⟩

end DirectedTriangle.Predictor
