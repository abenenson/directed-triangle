module
public import DirectedTriangle.Terminal
public import DirectedTriangle.Initial

/-! # Exact left perturbation for the first threshold

The remaining score obligation is stated explicitly as an existence
problem on regular laws. The reduction uses one fixed rational below
the requested supremum threshold.
-/

@[expose] public section
noncomputable section
namespace DirectedTriangle
open Census

/-- Working degree for the first score. -/
def firstDegree : ℝ := 337898979999 / 1000000000000

/-- Multiplier α in k² ≤ αh used in the first test. -/
def firstAlpha : ℝ := 12759 / 25000

theorem first_prior {V : Type} [Fintype V] {m : ℕ} (h : Minimal firstDegree m) :
    Prior V m firstDegree firstAlpha :=
  initial_prior h (by norm_num [firstDegree]) (by norm_num [firstAlpha])
    (by norm_num [firstDegree, firstAlpha])

/-- A score with the stated five-position upper bounds would suffice.
Its expectation and all of these bounds must hold on the same law. -/
theorem strict_first_of_majorization
    (score : ∀ (V : Type) [Fintype V] (G : Graph V) (p : Law V),
      Regular G p firstDegree firstAlpha →
      ∃ f : (Fin 6 → V) → ℝ, 0 ≤ (p.iid (Fin 6)).avg f ∧
        Majorizes G f (2^190) FirstUpper) :
    cStar < 33789898 / 100000000 := by
  refine strict_of_regular_exclusion (d := firstDegree) (α := firstAlpha)
    (by norm_num [firstDegree]) (by norm_num [firstDegree]) (by norm_num [firstDegree])
    (by norm_num [firstAlpha]) (fun _ _ h ↦ first_prior h) ?_
  intro V fv G p h
  obtain ⟨f, he, hb⟩ := score V G p h
  exact first_exclusion p hb he

end DirectedTriangle
