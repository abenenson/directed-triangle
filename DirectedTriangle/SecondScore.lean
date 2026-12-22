module
public import DirectedTriangle.SecondPredictors
public import DirectedTriangle.SecondBase
public import DirectedTriangle.SecondTerminal

/-! # Second-stage score and its exact numerical obligations -/

@[expose] public section
namespace DirectedTriangle.Second
open Census

noncomputable def score := ordinary.add (Predictor.part predictors params)

theorem correct : score.Correct :=
  Part.Correct.add ordinary_correct (Predictor.correct predictors params)

theorem positive : score.Positive params :=
  Part.Positive.add ordinary_positive (Predictor.part_positive predictors params)

noncomputable def verify := score.rows.upperCheck SecondUpper

theorem exclude (h : ∀ k < 317, verify k = true)
    {V : Type} [Fintype V] {G : Graph V} {p : Law V}
    (hr : Regular G p params.t params.α) : False := by
  obtain ⟨f, he, hb⟩ := Part.score_bound p (params.of_regular hr rfl) correct positive
    (b := SecondUpper) h
  exact second_exclusion p hb he

end DirectedTriangle.Second
