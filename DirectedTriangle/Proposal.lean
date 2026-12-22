module
public import DirectedTriangle.Gram

/-! # Propose matrix data from a factor array

The elaborator produces only numbers and binary lookup trees. The
independent range and row checks are the authority on these numbers.
-/

@[expose] public section
namespace DirectedTriangle.Gram

def branch (i pivot left right : ℕ) : ℕ := bif Nat.blt i pivot then left else right

open Lean

private meta partial def lookupBody (v : Array Nat) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then mkNatLit (v[lo]?.getD 0)
  else
    let m := (lo + hi) / 2
    mkApp4 (mkConst ``branch) (.bvar 0) (mkNatLit m) (lookupBody v lo m) (lookupBody v m hi)

private meta def lookup (v : Array Nat) : Expr :=
  .lam `i (mkConst ``Nat) (lookupBody v 0 v.size) .default

/-- The input is a sequence of shifted factors in rows of n
coordinates. The first entry in each row goes in the low digit. -/
scoped elab "gramData " len:num s:str : term => do
  let n := len.getNat
  if n == 0 then throwError "empty coordinate set"
  let mut u := #[]
  let mut t := 0
  let mut column := 0
  let mut v := 0
  let mut count := 0
  for c in s.getString.toList do
    if c.isWhitespace then continue
    if c.isDigit then t := t * 16 + (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then t := t * 16 + (c.toNat - 'a'.toNat) + 10
    else throwError "malformed factor"
    count := count + 1
    if count == 13 then
      v := v + (t <<< (192*column))
      column := column + 1
      t := 0
      count := 0
      if column == n then
        u := u.push v
        v := 0
        column := 0
  if count != 0 || column != 0 then throwError "incomplete row"
  let s := 2^48
  let unit := ((1 <<< (192*n)) - 1) / (2^192-1)
  let debit := s * u.foldl (· + ·) 0
  let credit := (2^112 + u.size * (s*s)) * unit
  let mut mat := #[]
  for i in [:n] do
    let mut x := 0
    let mut y := 0
    for r in u do
      let a := (r >>> (192*i)) % 2^192
      x := x + a
      y := y + a * r
    mat := mat.push (credit + y - (debit + s*x*unit))
  return mkApp4 (mkConst ``Gram.mk) (mkNatLit n) (mkNatLit u.size) (lookup u) (lookup mat)

end DirectedTriangle.Gram
