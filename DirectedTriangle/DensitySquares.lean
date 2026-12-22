module
public import DirectedTriangle.DensityGrams
public import DirectedTriangle.Squares

/-! # Unconditional square blocks for the density score -/

@[expose] public section
namespace DirectedTriangle

namespace Density

def pairGram (i : ℕ) : {g : Gram // g.Valid ∧ g.n = 243} :=
  if i < 1 then
    if i = 0 then ⟨g1, g1_ok, rfl⟩ else emptyGram _
  else
    if i = 1 then ⟨g2, g2_ok, rfl⟩ else emptyGram _

def singleGram (i : ℕ) : {g : Gram // g.Valid ∧ g.n = 81} :=
  if i < 138 then
    if i < 74 then
      if i < 10 then
        if i < 5 then
          if i < 1 then
            if i = 0 then ⟨g3, g3_ok, rfl⟩ else emptyGram _
          else
            if i = 1 then ⟨g4, g4_ok, rfl⟩ else emptyGram _
        else
          if i < 6 then
            if i = 5 then ⟨g5, g5_ok, rfl⟩ else emptyGram _
          else
            if i = 6 then ⟨g6, g6_ok, rfl⟩ else emptyGram _
      else
        if i < 69 then
          if i < 21 then
            if i = 10 then ⟨g7, g7_ok, rfl⟩ else emptyGram _
          else
            if i = 21 then ⟨g12, g12_ok, rfl⟩ else emptyGram _
        else
          if i < 70 then
            if i = 69 then ⟨g8, g8_ok, rfl⟩ else emptyGram _
          else
            if i = 70 then ⟨g9, g9_ok, rfl⟩ else emptyGram _
    else
      if i < 85 then
        if i < 81 then
          if i < 80 then
            if i = 74 then ⟨g10, g10_ok, rfl⟩ else emptyGram _
          else
            if i = 80 then ⟨g13, g13_ok, rfl⟩ else emptyGram _
        else
          if i < 84 then
            if i = 81 then ⟨g14, g14_ok, rfl⟩ else emptyGram _
          else
            if i = 84 then ⟨g15, g15_ok, rfl⟩ else emptyGram _
      else
        if i < 88 then
          if i < 86 then
            if i = 85 then ⟨g16, g16_ok, rfl⟩ else emptyGram _
          else
            if i = 86 then ⟨g17, g17_ok, rfl⟩ else emptyGram _
        else
          if i < 90 then
            if i = 88 then ⟨g18, g18_ok, rfl⟩ else emptyGram _
          else
            if i = 90 then ⟨g19, g19_ok, rfl⟩ else emptyGram _
  else
    if i < 346 then
      if i < 154 then
        if i < 149 then
          if i < 148 then
            if i = 138 then ⟨g11, g11_ok, rfl⟩ else emptyGram _
          else
            if i = 148 then ⟨g20, g20_ok, rfl⟩ else emptyGram _
        else
          if i < 150 then
            if i = 149 then ⟨g21, g21_ok, rfl⟩ else emptyGram _
          else
            if i = 150 then ⟨g22, g22_ok, rfl⟩ else emptyGram _
      else
        if i < 341 then
          if i < 340 then
            if i = 154 then ⟨g23, g23_ok, rfl⟩ else emptyGram _
          else
            if i = 340 then ⟨g24, g24_ok, rfl⟩ else emptyGram _
        else
          if i < 344 then
            if i = 341 then ⟨g25, g25_ok, rfl⟩ else emptyGram _
          else
            if i = 344 then ⟨g26, g26_ok, rfl⟩ else emptyGram _
    else
      if i < 420 then
        if i < 408 then
          if i < 361 then
            if i = 346 then ⟨g27, g27_ok, rfl⟩ else emptyGram _
          else
            if i = 361 then ⟨g30, g30_ok, rfl⟩ else emptyGram _
        else
          if i < 410 then
            if i = 408 then ⟨g28, g28_ok, rfl⟩ else emptyGram _
          else
            if i = 410 then ⟨g29, g29_ok, rfl⟩ else emptyGram _
      else
        if i < 681 then
          if i < 426 then
            if i = 420 then ⟨g31, g31_ok, rfl⟩ else emptyGram _
          else
            if i = 426 then ⟨g32, g32_ok, rfl⟩ else emptyGram _
        else
          if i < 1365 then
            if i = 681 then ⟨g33, g33_ok, rfl⟩ else emptyGram _
          else
            if i = 1365 then ⟨g34, g34_ok, rfl⟩ else emptyGram _

def squares : Squares := ⟨g0, fun i ↦ (pairGram i).val, fun i ↦ (singleGram i).val⟩

theorem squares_ok : squares.Valid :=
  ⟨g0_ok, rfl, fun i ↦ (pairGram i).property.1, fun i ↦ (pairGram i).property.2,
    fun i ↦ (singleGram i).property.1, fun i ↦ (singleGram i).property.2⟩

end Density
end DirectedTriangle
