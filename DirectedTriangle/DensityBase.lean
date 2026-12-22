module
public import DirectedTriangle.DensityLocal
public import DirectedTriangle.DensitySquares
public import DirectedTriangle.DensitySingles

/-! # Degree, linear, square, and fixed-tangent terms -/

@[expose] public section
namespace DirectedTriangle.Density

def params : Stage := ⟨181980000000, 338270000000, 51200, false⟩

noncomputable def ordinary : Part :=
  squares.part |>.add
  (singles.part params) |>.add
  (onePart params one0) |>.add
  (onePart params one1) |>.add
  (threePart params three) |>.add
  (SquareTangent.part params two) |>.add
  (Fixed.part four params)

theorem ordinary_correct : ordinary.Correct :=
  Part.Correct.add (
    Part.Correct.add (
    Part.Correct.add (
    Part.Correct.add (
    Part.Correct.add (
    Part.Correct.add (
    squares_ok.correct)
    (singles.correct params))
    (one_correct params one0))
    (one_correct params one1))
    (three_correct params three))
    (SquareTangent.correct params two))
    (Fixed.correct four params)

theorem ordinary_positive : ordinary.Positive params :=
  Part.Positive.add (
    Part.Positive.add (
    Part.Positive.add (
    Part.Positive.add (
    Part.Positive.add (
    Part.Positive.add (
    (squares_ok.positive params))
    (singles.positive params))
    (one_positive params one0))
    (one_positive params one1))
    (three_positive params three))
    (SquareTangent.positive params two))
    (Fixed.positive four params)

end DirectedTriangle.Density
