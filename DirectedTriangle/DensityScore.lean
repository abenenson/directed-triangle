module
public import DirectedTriangle.DensityBase
public import DirectedTriangle.DensityPredictors
public import DirectedTriangle.DensityTerminal
public import DirectedTriangle.Wide

/-! # Density objective on two independent positions -/

@[expose] public section
noncomputable section
namespace DirectedTriangle.Density
open Census
open scoped Classical

def multiplier : ℕ := 48304729532165456530505728
def intercept : ℕ := 38555810558496000000
def ceiling : ℝ := 66 / 25 * (9099 / 50000)^2

def objective : Part where
  vec w := Vec.scale multiplier ((Vec.scale intercept Vec.unit).sub
    (if field w 0 = 0 then Vec.scale scale Vec.unit else Vec.zero))
  test _ := true
  score G a b _ _ _ _ := (multiplier : ℝ) *
    (intercept - scale * ind (¬G.arc a b ∧ ¬G.arc b a))

theorem objective_correct : objective.Correct := by
  intro V G v w hv _ y z hz _
  have h : field w 0 = G.digit (v 0) (v 1) := hv.entry 0 1 (by decide)
  have e : field w 0 = 0 ↔ ¬G.arc (v 0) (v 1) ∧ ¬G.arc (v 1) (v 0) := by
    rw [h, Graph.digit]
    split_ifs <;> simp_all
  have u := Vec.eval_unit hz
  have hi : (Vec.scale intercept Vec.unit).Eval z intercept := by
    simpa only [mul_one] using u.scale intercept hz
  apply Vec.Eval.scale _ _ hz
  apply hi.sub _ hz
  rw [ind, ← e]
  split
  · exact u.scale scale hz
  · simpa only [mul_zero] using Vec.eval_zero z

variable {V : Type} [Fintype V] {G : Graph V} {p : Law V}

theorem objective_positive (hh : p.holes G (fun _ ↦ True) ≤ ceiling) :
    0 ≤ (objective.score G).mean p := by
  unfold Score.mean objective
  simp only [Law.avg_const, Law.avg_mul, Law.avg_sub]
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  simp only [Law.holes, Law.mass, true_and] at hh
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg scale)).trans
    (by norm_num [scale, ceiling, intercept])

def score := (ordinary.add (Predictor.widePart predictors params)).add objective

theorem correct : score.Correct :=
  Part.Correct.add (Part.Correct.add ordinary_correct
    (Predictor.wide_correct predictors params)) objective_correct

def verify := score.rows.upperCheck DensityUpper

theorem exclude (h : ∀ k < 317, verify k = true) (hc : params.Context G p)
    (bounds : ∀ U, p.Bounds G U params.b params.α)
    (hh : p.holes G (fun _ ↦ True) ≤ ceiling) : False := by
  have test : ∀ k < level5.size, score.rows.upperCheck DensityUpper k = true := h
  have ht := Part.checked G test
  apply density_exclusion p (Rows.majorize (correct.sound G) test)
  rw [Score.mean_eq, score, Part.mean_add, Part.mean_add]
  exact add_nonneg (add_nonneg (ordinary_positive G p hc ht.left.left)
    (Predictor.wide_part_positive predictors params hc bounds ht.left.right))
    (objective_positive hh)

end DirectedTriangle.Density
