module
public import DirectedTriangle.Lanes
public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite sums of packed rows -/

@[expose] public section
namespace DirectedTriangle.Lanes

/-- A finite sum without list or iterator allocation. -/
def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => accum f k + f k

variable {w n m r j : ℕ} {f : ℕ → ℕ}

theorem accum_eq (f : ℕ → ℕ) (r : ℕ) :
    accum f r = ∑ i : Fin r, f i := by
  induction r with
  | zero => simp [accum]
  | succ r ih => rw [accum, ih, Fin.sum_univ_castSucc]; rfl

theorem accum_le (h : ∀ i < r, f i ≤ m) : accum f r ≤ r*m := by
  induction r with
  | zero => simp [accum]
  | succ r ih =>
    rw [accum, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi ↦ h i (by omega))) (h r (by omega))

theorem accum_fits (h : ∀ i < r, Fits w n (f i) m) (hr : r*m < base w) :
    Fits w n (accum f r) (r*m) := by
  induction r with
  | zero => simp [Fits, accum, get]
  | succ r ih =>
    rw [Nat.succ_mul] at hr ⊢
    exact (ih (fun i hi ↦ h i (by omega)) (by omega)).add (h r (by omega)) hr

theorem get_accum (h : ∀ i < r, Fits w n (f i) m) (hr : r*m < base w)
    (hj : j < n) : get w (accum f r) j = ∑ i : Fin r, get w (f i) j := by
  induction r with
  | zero => simp [accum, get]
  | succ r ih =>
    rw [Nat.succ_mul] at hr
    have h' : ∀ i < r, Fits w n (f i) m := fun i hi ↦ h i (by omega)
    have hr' : r*m < base w := by omega
    rw [accum, Fin.sum_univ_castSucc, get_add (accum_fits h' hr') (h r (by omega)) hr hj,
      ih h' hr']
    rfl

theorem fits_const {a : ℕ} (hw : 0 < w) (ha : a < base w) :
    Fits w n (a * ones w n) a := fun _ hj ↦ (get_const hw hj ha).le

end DirectedTriangle.Lanes
