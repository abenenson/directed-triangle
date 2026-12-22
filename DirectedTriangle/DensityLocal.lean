module
public import DirectedTriangle.SquareTangent
public import DirectedTriangle.DensityGrams

/-! # Proposed conditioned terms in the labelled coordinates -/

@[expose] public section
namespace DirectedTriangle.Density
set_option Elab.async false
set_option maxHeartbeats 2000000

def one0 : ProductTest 1 := ⟨⟨g35, g35_ok, rfl⟩, .localRule [[0]] 0⟩
def one1 : ProductTest 1 := ⟨⟨g49, g49_ok, rfl⟩, .degree 0⟩

def threePage0 (i : ℕ) : List (ProductTest 3) :=
  if i < 9 then
    if i < 1 then
      if i = 0 then
        [
    ⟨⟨g50, g50_ok, rfl⟩, .degree 0⟩]
      else []
    else
      if i < 5 then
        if i = 1 then
          [
    ⟨⟨g51, g51_ok, rfl⟩, .degree 0⟩,
    ⟨⟨g52, g52_ok, rfl⟩, .degree 1⟩,
    ⟨⟨g53, g53_ok, rfl⟩, .degree 2⟩]
        else []
      else
        if i = 5 then
          [
    ⟨⟨g54, g54_ok, rfl⟩, .degree 0⟩,
    ⟨⟨g55, g55_ok, rfl⟩, .degree 1⟩]
        else []
  else
    if i < 20 then
      if i < 10 then
        if i = 9 then
          [
    ⟨⟨g47, g47_ok, rfl⟩, .localRule [[0, 1]] 1⟩,
    ⟨⟨g48, g48_ok, rfl⟩, .localRule [[0, 2]] 0⟩,
    ⟨⟨g56, g56_ok, rfl⟩, .degree 0⟩,
    ⟨⟨g57, g57_ok, rfl⟩, .degree 1⟩,
    ⟨⟨g58, g58_ok, rfl⟩, .degree 2⟩]
        else []
      else
        if i = 10 then
          [
    ⟨⟨g38, g38_ok, rfl⟩, .localRule [[0, 1, 2]] 0⟩]
        else []
    else
      if i < 21 then
        if i = 20 then
          [
    ⟨⟨g36, g36_ok, rfl⟩, .localRule [[0, 1]] 2⟩,
    ⟨⟨g59, g59_ok, rfl⟩, .degree 0⟩,
    ⟨⟨g60, g60_ok, rfl⟩, .degree 2⟩]
        else []
      else
        if i = 21 then
          [
    ⟨⟨g37, g37_ok, rfl⟩, .localRule [[0, 1]] 1⟩,
    ⟨⟨g39, g39_ok, rfl⟩, .localRule [[0, 1, 2]] 2⟩,
    ⟨⟨g61, g61_ok, rfl⟩, .degree 0⟩,
    ⟨⟨g62, g62_ok, rfl⟩, .degree 1⟩,
    ⟨⟨g63, g63_ok, rfl⟩, .degree 2⟩]
        else []

def three (i : ℕ) : List (ProductTest 3) :=
  threePage0 i

def twoPage0 (i : ℕ) : List (SquareTangent) :=
  if i = 1 then
    [
    ⟨⟨g40, g40_ok, rfl⟩, ⟨[[0, 1]], 1, 0, 210000⟩⟩,
    ⟨⟨g41, g41_ok, rfl⟩, ⟨[[0, 1]], 1, 0, 332500⟩⟩,
    ⟨⟨g42, g42_ok, rfl⟩, ⟨[[0, 1]], 1, 0, 420000⟩⟩,
    ⟨⟨g43, g43_ok, rfl⟩, ⟨[[0, 1]], 1, 0, 700000⟩⟩,
    ⟨⟨g44, g44_ok, rfl⟩, ⟨[[0, 1]], 1, 0, 1050000⟩⟩,
    ⟨⟨g45, g45_ok, rfl⟩, ⟨[[0, 1]], 1, 0, 1750000⟩⟩,
    ⟨⟨g46, g46_ok, rfl⟩, ⟨[[0, 1]], 1, 0, 3000000⟩⟩]
  else []

def two (i : ℕ) : List (SquareTangent) :=
  twoPage0 i

def fourPage0 (i : ℕ) : List (Fixed) :=
  if i < 2058 then
    if i < 533 then
      if i = 410 then
        [
    ⟨1603850467053251353116672, ⟨[[0, 1, 2, 3]], 0, 0, 280000⟩⟩,
    ⟨1616648107780661475016704, ⟨[[0, 1, 2, 3]], 0, 0, 315000⟩⟩,
    ⟨1607314424698701659242496, ⟨[[0, 1, 2, 3]], 0, 0, 350000⟩⟩,
    ⟨1576097915310677677834240, ⟨[[0, 1, 2, 3]], 0, 0, 385000⟩⟩,
    ⟨1552935190151104405962752, ⟨[[0, 1, 2, 3]], 0, 0, 402500⟩⟩,
    ⟨1525305017396535029137408, ⟨[[0, 1, 2, 3]], 0, 0, 420000⟩⟩]
      else []
    else
      if i = 533 then
        [
    ⟨23395187086862448347578368, ⟨[[0, 1, 2]], 2, 0, 84000⟩⟩,
    ⟨13263707675968415738101760, ⟨[[0, 1, 2]], 2, 0, 168000⟩⟩,
    ⟨9542164820722820319281152, ⟨[[0, 1, 2]], 2, 0, 245000⟩⟩,
    ⟨8461319593158214993051648, ⟨[[0, 1, 2]], 2, 0, 280000⟩⟩,
    ⟨7597683528518887828094976, ⟨[[0, 1, 2]], 2, 0, 315000⟩⟩,
    ⟨6891123945631664956243968, ⟨[[0, 1, 2]], 2, 0, 350000⟩⟩,
    ⟨6302004008310119547797504, ⟨[[0, 1, 2]], 2, 0, 385000⟩⟩,
    ⟨6042626289160692395147264, ⟨[[0, 1, 2]], 2, 0, 402500⟩⟩,
    ⟨5803084348756666408239104, ⟨[[0, 1, 2]], 2, 0, 420000⟩⟩,
    ⟨3906283683822997633761280, ⟨[[0, 1, 2]], 2, 0, 630000⟩⟩]
      else []
  else
    if i < 2133 then
      if i = 2058 then
        [
    ⟨16165748043623185483038720, ⟨[[0, 1, 2]], 0, 0, 168000⟩⟩,
    ⟨11449542831198297974112256, ⟨[[0, 1, 2]], 0, 0, 245000⟩⟩,
    ⟨10097186672746934334128128, ⟨[[0, 1, 2]], 0, 0, 280000⟩⟩,
    ⟨9024302254404108155879424, ⟨[[0, 1, 2]], 0, 0, 315000⟩⟩,
    ⟨8152312533095491984949248, ⟨[[0, 1, 2]], 0, 0, 350000⟩⟩,
    ⟨7429605879602278599491584, ⟨[[0, 1, 2]], 0, 0, 385000⟩⟩,
    ⟨7112745964777640697004032, ⟨[[0, 1, 2]], 0, 0, 402500⟩⟩,
    ⟨6820872275751427943432192, ⟨[[0, 1, 2]], 0, 0, 420000⟩⟩]
      else []
    else
      if i = 2133 then
        [
    ⟨1450574009586995806863360, ⟨[[0, 1, 2]], 2, 0, 280000⟩⟩,
    ⟨1446928182673596441690112, ⟨[[0, 1, 2]], 2, 0, 315000⟩⟩,
    ⟨1425429793832540653486080, ⟨[[0, 1, 2]], 2, 0, 350000⟩⟩,
    ⟨1387162182485886977966080, ⟨[[0, 1, 2]], 2, 0, 385000⟩⟩,
    ⟨1362471311482523379302400, ⟨[[0, 1, 2]], 2, 0, 402500⟩⟩,
    ⟨1334601449202474159177728, ⟨[[0, 1, 2]], 2, 0, 420000⟩⟩]
      else []

def four (i : ℕ) : List (Fixed) :=
  fourPage0 i


end DirectedTriangle.Density
