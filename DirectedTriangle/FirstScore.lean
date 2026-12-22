module
public import DirectedTriangle.FirstPredictors
public import DirectedTriangle.FirstBase
public import DirectedTriangle.Bridge

/-! # First-stage score and its exact numerical obligations -/

@[expose] public section
namespace DirectedTriangle.First
open Census

noncomputable def score := ordinary.add (Predictor.part predictors params)

theorem correct : score.Correct :=
  Part.Correct.add ordinary_correct (Predictor.correct predictors params)

theorem positive : score.Positive params :=
  Part.Positive.add ordinary_positive (Predictor.part_positive predictors params)

noncomputable def verify := score.rows.upperCheck FirstUpper

theorem sharp_of_check (h : ∀ k < 317, verify k = true) : cStar < 33789898 / 100000000 := by
  apply strict_first_of_majorization
  intro V fv G p hr
  have hd : params.t = firstDegree := by norm_num [Stage.t, firstDegree, params]
  have ha : params.α = firstAlpha := by norm_num [Stage.α, firstAlpha, params]
  rw [← hd, ← ha] at hr
  exact Part.score_bound p (params.of_regular hr rfl) correct positive h

theorem strict_of_check (h : ∀ k < 317, verify k = true) : cStar < 337899 / 1000000 :=
  (sharp_of_check h).trans (by norm_num)

end DirectedTriangle.First
