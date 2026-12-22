module
public import DirectedTriangle.Draw

/-! # Coordinates for the square factors -/

@[expose] public section
namespace DirectedTriangle.Census

/-- One two-bit field of the prefix word. -/
def field (w i : ℕ) := (w >>> (2*i)) % 4

def tri (ac bc ab : ℕ) := ac + 3*bc + 9*ab
def quad (ad bd cd ac bc : ℕ) := ad + 3*bd + 9*cd + 27*ac + 81*bc
def col4 (ax bx cx dx : ℕ) := ax + 3*bx + 9*cx + 27*dx

def sig3 (ab ac bc : ℕ) := ab + 4*ac + 16*bc
def sig4 (ab ac bc ad bd cd : ℕ) := sig3 ab ac bc + 64*ad + 256*bd + 1024*cd

def root3 (w : ℕ) := w % 64
def root4 (w : ℕ) := w % 4096
def left4 (w : ℕ) := col4 (field w 6) (field w 7) (field w 8) (field w 9)
def left2 (w : ℕ) := quad (field w 3) (field w 4) (field w 5) (field w 1) (field w 2)
def left0 (w : ℕ) := tri (field w 1) (field w 2) (field w 0)

theorem root3_eq (w : ℕ) : root3 w = sig3 (field w 0) (field w 1) (field w 2) := by
  norm_num [root3, sig3, field, Nat.shiftRight_eq_div_pow]
  omega

theorem root4_eq (w : ℕ) : root4 w =
    sig4 (field w 0) (field w 1) (field w 2) (field w 3) (field w 4) (field w 5) := by
  norm_num [root4, sig4, sig3, field, Nat.shiftRight_eq_div_pow]
  omega

variable {V : Type} {G : Graph V} {v : Fin 5 → V} {w z : ℕ} {y : V}

theorem Matches.entry (h : Matches G v (edge w)) (i j : Fin 5) (hij : i < j) :
    field w (j.val*(j.val-1)/2 + i.val) = G.digit (v i) (v j) := by
  have e : 2 * (j.val*(j.val-1)/2 + i.val) = j.val*(j.val-1) + 2*i.val := by
    have he : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
    rcases he with he | he | he | he | he <;> rw [he] <;> omega
  let u := w >>> (j.val * (j.val-1) + 2*i.val)
  have a : u % 2 = 1 ↔ G.arc (v i) (v j) := by
    simpa [edge, Fin.lt_def.mp hij, u] using h i j
  have b : u / 2 % 2 = 1 ↔ G.arc (v j) (v i) := by
    change u >>> 1 % 2 = 1 ↔ _
    simpa [edge, Fin.lt_def.mp hij, (Fin.lt_def.mp hij).not_gt, Nat.shiftRight_add, u] using h j i
  have ex : ¬(u % 2 = 1 ∧ u / 2 % 2 = 1) := fun he ↦ G.asymm (a.mp he.1) (b.mp he.2)
  rw [field, e]
  change u % 4 = _
  exact G.digit_eq (by omega) ((show u % 4 = 1 ↔ u % 2 = 1 by omega).trans a)
    ((show u % 4 = 2 ↔ u / 2 % 2 = 1 by omega).trans b)

theorem Column.entry (h : Column G v y z) (i : Fin 5) :
    trit z i = G.digit (v i) y :=
  G.digit_eq (Nat.mod_lt _ (by decide)) (h i).1 (h i).2

/-- Rewrite all fixed fields without normalizing unrelated expressions. -/
structure Reading (G : Graph V) (v : Fin 5 → V) (y : V) (w z : ℕ) : Prop where
  p0 : field w 0 = G.digit (v 0) (v 1)
  p1 : field w 1 = G.digit (v 0) (v 2)
  p2 : field w 2 = G.digit (v 1) (v 2)
  p3 : field w 3 = G.digit (v 0) (v 3)
  p4 : field w 4 = G.digit (v 1) (v 3)
  p5 : field w 5 = G.digit (v 2) (v 3)
  p6 : field w 6 = G.digit (v 0) (v 4)
  p7 : field w 7 = G.digit (v 1) (v 4)
  p8 : field w 8 = G.digit (v 2) (v 4)
  p9 : field w 9 = G.digit (v 3) (v 4)
  t0 : trit z 0 = G.digit (v 0) y
  t1 : trit z 1 = G.digit (v 1) y
  t2 : trit z 2 = G.digit (v 2) y
  t3 : trit z 3 = G.digit (v 3) y
  t4 : trit z 4 = G.digit (v 4) y

theorem reading (h : Matches G v (edge w)) (hy : Column G v y z) : Reading G v y w z :=
  ⟨h.entry 0 1 (by decide),
    h.entry 0 2 (by decide),
    h.entry 1 2 (by decide),
    h.entry 0 3 (by decide),
    h.entry 1 3 (by decide),
    h.entry 2 3 (by decide),
    h.entry 0 4 (by decide),
    h.entry 1 4 (by decide),
    h.entry 2 4 (by decide),
    h.entry 3 4 (by decide),
    hy.entry 0, hy.entry 1, hy.entry 2, hy.entry 3, hy.entry 4⟩

theorem last4 (z : ℕ) :
    z / (81*3) * 81 + z%81 = col4 (trit z 0) (trit z 1) (trit z 2) (trit z 3) +
      z/243 * 81 := by
  norm_num [col4, trit]
  omega

theorem last2 (z : ℕ) : z / (9*9) * 9 + z%9 =
    trit z 0 + 3*trit z 1 + 9*trit z 4 + z/243 * 27 := by
  norm_num [trit]
  omega

theorem last0 (z : ℕ) : z / (1*27)*1 + z%1 =
    trit z 3 + 3*trit z 4 + z/243 * 9 := by
  norm_num [trit]
  omega

end DirectedTriangle.Census
