module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring

/-! # Parallel integer arithmetic

All digits are natural numbers. Explicit bounds below each operation
guarantee that carries cannot alter another entry, including entries
corresponding to inadmissible extensions.
-/

@[expose] public section
namespace DirectedTriangle.Lanes

/-- Radix for a packed vector. -/
def base (w : ℕ) := 2 ^ w

/-- The i-th unsigned digit. -/
def get (w v i : ℕ) := v / base w ^ i % base w

/-- Uniform bound for an initial segment. -/
def Fits (w n v m : ℕ) := ∀ i < n, get w v i ≤ m

variable {w n x y m l a b i : ℕ}

theorem positive (w : ℕ) : 0 < base w := Nat.two_pow_pos w

theorem get_shift (w v i : ℕ) :
    get w v i = (v >>> (w * i)) % 2 ^ w := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rfl

theorem get_and (w x y i : ℕ) :
    get w (x &&& y) i = (get w x i &&& get w y i) := by
  rw [get_shift, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, get_shift, get_shift]

theorem get_or (w x y i : ℕ) :
    get w (x ||| y) i = (get w x i ||| get w y i) := by
  rw [get_shift, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow, get_shift, get_shift]

theorem get_next (w x i : ℕ) : get w x (i + 1) = get w (x / base w) i := by
  rw [get, get, Nat.div_div_eq_div_mul, pow_succ']

theorem get_zero (w x : ℕ) : get w x 0 = x % base w := by simp [get]

theorem Fits.tail (h : Fits w (n + 1) x m) : Fits w n (x / base w) m :=
  fun i hi ↦ by rw [← get_next]; exact h (i+1) (Nat.succ_lt_succ hi)

/-- No carry enters or leaves a digit of a nonnegative linear combination. -/
theorem get_linear (hx : Fits w n x m) (hy : Fits w n y l)
    (h : a * m + b * l < base w) (hi : i < n) :
    get w (a*x + b*y) i = a * get w x i + b * get w y i := by
  induction i generalizing n x y with
  | zero =>
    have lo := (Nat.add_le_add
      (Nat.mul_le_mul_left a (hx 0 hi)) (Nat.mul_le_mul_left b (hy 0 hi))).trans_lt h
    simp only [get_zero] at *
    calc
      _ = (a * (x % base w) + b * (y % base w)) % base w := by
        rw [Nat.add_mod, Nat.add_mod (a * (x % base w)), Nat.mul_mod_mod, Nat.mul_mod_mod]
      _ = _ := Nat.mod_eq_of_lt lo
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have lo : a * (x % base w) + b * (y % base w) < base w := by
        simpa only [get_zero] using (Nat.add_le_add
          (Nat.mul_le_mul_left a (hx 0 (by omega)))
          (Nat.mul_le_mul_left b (hy 0 (by omega)))).trans_lt h
      have eq : (a*x + b*y) / base w = a * (x / base w) + b * (y / base w) := by
        have split : a*x + b*y =
            (a*(x%base w) + b*(y%base w)) + base w * (a*(x/base w) + b*(y/base w)) := by
          calc
            _ = a*(x%base w + base w*(x/base w)) +
                b*(y%base w + base w*(y/base w)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
            _ = _ := by ring
        rw [split, Nat.add_mul_div_left _ _ (positive w), Nat.div_eq_of_lt lo, zero_add]
      rw [get_next, eq, get_next, get_next]
      exact ih hx.tail hy.tail (by omega)

theorem get_add (hx : Fits w n x m) (hy : Fits w n y l) (h : m+l < base w)
    (hi : i < n) : get w (x+y) i = get w x i + get w y i := by
  simpa only [one_mul] using
    get_linear (a := 1) (b := 1) hx hy (by simpa using h) hi

theorem get_scale (hx : Fits w n x m) (h : a*m < base w)
    (hi : i < n) : get w (a*x) i = a * get w x i := by
  simpa only [zero_mul, add_zero] using
    get_linear (a := a) (b := 0) hx hx (by simpa using h) hi

theorem Fits.add (hx : Fits w n x m) (hy : Fits w n y l)
    (h : m+l < base w) : Fits w n (x+y) (m+l) := by
  intro i hi
  rw [get_add hx hy h hi]
  exact Nat.add_le_add (hx i hi) (hy i hi)

theorem Fits.scale (hx : Fits w n x m) (h : a*m < base w) : Fits w n (a*x) (a*m) := by
  intro i hi
  rw [get_scale hx h hi]
  exact Nat.mul_le_mul_left _ (hx i hi)

/-- An all-ones column in time independent of the number of entries
apart from the size of the integers. -/
def ones (w n : ℕ) := ((1 <<< (w*n)) - 1) / (base w - 1)

theorem base_gt (hw : 0 < w) : 1 < base w := Nat.one_lt_two_pow hw.ne'

theorem ones_mul (hw : 0 < w) (n : ℕ) :
    ones w n * (base w - 1) + 1 = base w ^ n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have hb := base_gt hw
    have eq : (1 + base w * ones w n) * (base w - 1) + 1 = base w ^ (n+1) := by
      rw [pow_succ', ← ih, add_mul, one_mul, add_comm (base w - 1), add_assoc,
        Nat.sub_add_cancel hb.le]
      ring
    have one : ones w (n+1) = 1 + base w * ones w n := by
      apply Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hb)
      rw [Nat.shiftLeft_eq, one_mul, Nat.pow_mul, ← show base w = 2 ^ w from rfl,
        ← eq, Nat.add_sub_cancel]
    rwa [one]

theorem ones_next (hw : 0 < w) (n : ℕ) : ones w (n+1) = 1 + base w * ones w n := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (base_gt hw))
  apply Nat.add_right_cancel (m := 1)
  rw [ones_mul hw, pow_succ', ← ones_mul hw n, add_mul, one_mul,
    add_comm (base w - 1), add_assoc, Nat.sub_add_cancel (base_gt hw).le]
  ring

theorem get_ones (hw : 0 < w) (hi : i < n) : get w (ones w n) i = 1 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [get_zero, ones_next hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (base_gt hw)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [get_next, ones_next hw, Nat.add_mul_div_left _ _ (positive w),
        Nat.div_eq_of_lt (base_gt hw), zero_add]
      exact ih (by omega)

theorem get_const (hw : 0 < w) (hi : i < n) (ha : a < base w) :
    get w (a * ones w n) i = a := by
  have ho : Fits w n (ones w n) 1 := fun _ h ↦ (get_ones hw h).le
  rw [get_scale ho (by simpa using ha) hi, get_ones hw hi, mul_one]

/-- One bitwise comparison checks all the proposed digits. -/
theorem fits_of_mask (hw : 0 < w) (hm : m < base w)
    (h : x &&& (m * ones w n) = x) : Fits w n x m := by
  intro j hj
  have e := congrArg (fun v ↦ get w v j) h
  change get w (x &&& (m * ones w n)) j = get w x j at e
  rw [get_and, get_const hw hj hm] at e
  exact e ▸ Nat.and_le_right

end DirectedTriangle.Lanes
