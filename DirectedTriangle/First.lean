module
public import DirectedTriangle.FirstChecks

/-! # First strict supremum bound -/

@[expose] public section
namespace DirectedTriangle

/-- The sharper endpoint using the same records at the smaller working degree. -/
theorem first_sharp : cStar < 33789898 / 100000000 :=
  First.sharp_of_check First.verified

/-- A uniform strict bound over all finite triangle-free orientations. -/
theorem first_bound : cStar < 337899 / 1000000 :=
  First.strict_of_check First.verified

end DirectedTriangle
