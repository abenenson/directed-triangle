module
public import DirectedTriangle.SecondLocal
public import DirectedTriangle.SecondSquares
public import DirectedTriangle.SecondSingles

/-! # Degree, linear, square, and fixed-tangent terms -/

@[expose] public section
namespace DirectedTriangle.Second

def params : Stage := ⟨337498996999, 337498996999, 37900, true⟩

noncomputable def ordinary : Part :=
  squares.part |>.add
  (singles.part params) |>.add
  (onePart params one0) |>.add
  (threePart params three) |>.add
  (SquareTangent.part params two) |>.add
  (Fixed.part four params)

theorem ordinary_correct : ordinary.Correct :=
  Part.Correct.add (
    Part.Correct.add (
    Part.Correct.add (
    Part.Correct.add (
    Part.Correct.add (
    squares_ok.correct)
    (singles.correct params))
    (one_correct params one0))
    (three_correct params three))
    (SquareTangent.correct params two))
    (Fixed.correct four params)

theorem ordinary_positive : ordinary.Positive params :=
  Part.Positive.add (
    Part.Positive.add (
    Part.Positive.add (
    Part.Positive.add (
    Part.Positive.add (
    (squares_ok.positive params))
    (singles.positive params))
    (one_positive params one0))
    (three_positive params three))
    (SquareTangent.positive params two))
    (Fixed.positive four params)

end DirectedTriangle.Second
