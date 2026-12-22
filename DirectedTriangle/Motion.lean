module
public import DirectedTriangle.Gram

/-! # Swapping adjacent ternary coordinates

All 243 extensions fit side by side. The change in the column index
can take only five values. Each shift has a disjoint mask, checked on
all columns once and reused for every row.
-/

@[expose] public section
namespace DirectedTriangle.Census
open Lanes (get Fits get_and get_or get_shift)

def radix := 192

/-- All low bits for a given number of columns. -/
def low (n : ℕ) := (1 <<< (radix*n)) - 1

/-- All columns with one specified trit. -/
def stripe (i a : ℕ) :=
  ((low 243 / low (3 * 3^i)) * low (3^i)) <<< (radix*a*3^i)

def cross (q a b : ℕ) := stripe q a &&& stripe (q+1) b

def mask (q : ℕ) : ℕ → ℕ
  | 0 => cross q 0 2
  | 1 => cross q 0 1 ||| cross q 1 2
  | 2 => cross q 0 0 ||| cross q 1 1 ||| cross q 2 2
  | 3 => cross q 1 0 ||| cross q 2 1
  | _ => cross q 2 0

def jump (q : ℕ) := 2 * 3^q

def selected (q z : ℕ) := trit z q + 2 - trit z (q+1)

def nextCol (q z : ℕ) := z + selected q z * jump q - 2 * jump q

def nextPos (q i : ℕ) := if i = q then q+1 else if i = q+1 then q else i

/-- Action on a packed row. -/
def slide (q c v : ℕ) :=
  ((v <<< (radix*(2*jump q))) >>> (radix*(c*jump q))) &&& mask q c

def swapRow (q v : ℕ) :=
  slide q 0 v ||| slide q 1 v ||| slide q 2 v ||| slide q 3 v ||| slide q 4 v

def slideTest (q z : ℕ) : Bool :=
  selected q z < 5 && nextCol q z < 243 &&
    selected q z * jump q + z == 2 * jump q + nextCol q z &&
    every (fun i ↦ trit (nextCol q z) i == trit z (nextPos q i)) 5 &&
    every (fun c ↦ Gram.read (mask q c) z ==
      if c == selected q z then 2^radix-1 else 0) 5

variable {q z c : ℕ}

theorem aligned (v z c a y : ℕ) (h : c + z = a + y) :
    get radix ((v <<< (radix*a)) >>> (radix*c)) z = get radix v y := by
  rw [get_shift, get_shift, ← Nat.shiftRight_add, ← Nat.mul_add, h, Nat.mul_add,
    Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ (radix*a), Nat.shiftLeft_eq,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

structure SlideOK (q z : ℕ) : Prop where
  sel : selected q z < 5
  bound : nextCol q z < 243
  offset : selected q z * jump q + z = 2 * jump q + nextCol q z
  incidence : ∀ i < 5, trit (nextCol q z) i = trit z (nextPos q i)
  masks : ∀ c < 5, get radix (mask q c) z = if c = selected q z then 2^radix-1 else 0

theorem slide_of_test (h : slideTest q z = true) : SlideOK q z := by
  simp only [slideTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,e⟩,f⟩,g⟩ := h
  refine ⟨a, b, e, fun i hi ↦ beq_iff_eq.mp (every_spec f i hi), fun i hi ↦ ?_⟩
  simpa only [Gram.read_eq, Gram.width, radix, beq_iff_eq] using every_spec g i hi

theorem SlideOK.cut (h : SlideOK q z) (v : ℕ) (hc : c < 5) :
    get radix (slide q c v) z = if c = selected q z then get radix v (nextCol q z) else 0 := by
  unfold slide
  rw [get_and, h.masks _ hc]
  split
  · rename_i e
    subst c
    rw [aligned _ _ _ _ _ h.offset, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  · simp

theorem SlideOK.swap (h : SlideOK q z) (v : ℕ) :
    get radix (swapRow q v) z = get radix v (nextCol q z) := by
  simp only [swapRow, get_or, h.cut v (show 0 < 5 by decide), h.cut v (show 1 < 5 by decide),
    h.cut v (show 2 < 5 by decide), h.cut v (show 3 < 5 by decide), h.cut v (show 4 < 5 by decide)]
  have hh := h.sel
  have he : selected q z = 0 ∨ selected q z = 1 ∨ selected q z = 2 ∨ selected q z = 3 ∨
      selected q z = 4 := by omega
  rcases he with he | he | he | he | he <;> simp [he]

set_option maxHeartbeats 6000000 in
theorem slide_all (hq : q < 4) (hz : z < 243) : SlideOK q z := by
  have hc : every (fun i ↦ every (slideTest i) 243) 4 = true := by decide +kernel
  exact slide_of_test (every_spec (every_spec hc q hq) z hz)

end DirectedTriangle.Census
