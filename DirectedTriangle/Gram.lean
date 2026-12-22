module
public import DirectedTriangle.Accumulate
public import DirectedTriangle.Six

/-! # Verification of integer sums of squares

With unsigned shifted factors u and offset s, each entry before shifting
is a sum of products (uᵢ − s)(uⱼ − s). Cross-multiplication checks a
whole row at once using only arithmetic on natural numbers.
-/

@[expose] public section
namespace DirectedTriangle
open Lanes
open Census (every every_spec)

/-- Proposed factors and matrix rows, each stored with unsigned digits. -/
structure Gram where
  n : ℕ
  r : ℕ
  u : ℕ → ℕ
  mat : ℕ → ℕ

namespace Gram

def width := 192
def shift := 2^48
def factorMask := 2^49-1
def bias := 2^112
def matMask := 2^113-1

variable (g : Gram)

/-- Fast extraction of a single entry. -/
def read (v i : ℕ) := (v >>> (width*i)) % (2^width)

theorem read_eq (v i : ℕ) : read v i = get width v i := (get_shift _ _ _).symm

def vectorSum := accum g.u g.r

def singleSum (i : ℕ) := accum (fun k ↦ read (g.u k) i) g.r

def dot (i : ℕ) := accum (fun k ↦ read (g.u k) i * g.u k) g.r

def debit (i : ℕ) := shift * (g.singleSum i * ones width g.n + g.vectorSum)

def credit (i : ℕ) := (bias + g.r * (shift*shift)) * ones width g.n + g.dot i

/-- Range and factorization test. -/
def check : Bool :=
  g.r ≤ 256 &&
  every (fun k ↦ (g.u k &&& (factorMask * ones width g.n)) == g.u k) g.r &&
  every (fun i ↦ (g.mat i &&& (matMask * ones width g.n)) == g.mat i &&
    g.mat i + g.debit i == g.credit i) g.n

structure Valid : Prop where
  rows : g.r ≤ 256
  factors : ∀ k < g.r, Fits width g.n (g.u k) factorMask
  matrix : ∀ i < g.n, Fits width g.n (g.mat i) matMask
  eqn : ∀ i < g.n, g.mat i + g.debit i = g.credit i

theorem verify (h : g.check = true) : g.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, fun k hk ↦ fits_of_mask (by decide) (by decide) ?_,
    fun i hi ↦ fits_of_mask (by decide) (by decide) ?_, fun i hi ↦ ?_⟩
  · exact beq_iff_eq.mp (every_spec h.1.2 k hk)
  · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (every_spec h.2 i hi)).1
  · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (every_spec h.2 i hi)).2

variable {g} {i j : ℕ}

theorem Valid.single_le (h : g.Valid) (hi : i < g.n) :
    g.singleSum i ≤ g.r * factorMask := by
  apply accum_le
  intro k hk
  rw [read_eq]
  exact h.factors k hk i hi

theorem Valid.dot_fits (h : g.Valid) (hi : i < g.n) (k : ℕ) (hk : k < g.r) :
    Fits width g.n (read (g.u k) i * g.u k) (factorMask * factorMask) := by
  rw [read_eq]
  have le := Nat.mul_le_mul_right factorMask (h.factors k hk i hi)
  exact fun j hj ↦ ((h.factors k hk).scale
    (le.trans_lt (show factorMask * factorMask < base width by decide)) j hj).trans le

theorem Valid.left (h : g.Valid) (hi : i < g.n) (hj : j < g.n) :
    get width (g.mat i + g.debit i) j = read (g.mat i) j +
      shift * (g.singleSum i + g.singleSum j) := by
  have hr := h.rows
  have hi' := h.single_le hi
  have hf : g.r * factorMask < base width := by
    unfold factorMask base width at *
    omega
  have hc := fits_const (n := g.n) (by decide : 0 < width) (hi'.trans_lt hf)
  have hv := accum_fits h.factors hf
  have hs : g.singleSum i + g.r * factorMask < base width := by
    unfold factorMask base width at *
    omega
  have hm : matMask + shift * (g.singleSum i + g.r * factorMask) < base width := by
    unfold factorMask base width shift matMask at *
    omega
  have hm' : shift * (g.singleSum i + g.r * factorMask) < base width := by omega
  unfold debit vectorSum
  rw [get_add (h.matrix i hi) ((hc.add hv hs).scale hm') hm hj,
    get_scale (hc.add hv hs) hm' hj, get_add hc hv hs hj, get_const (by decide) hj
    (hi'.trans_lt hf), get_accum h.factors hf hj]
  simp only [read_eq, singleSum, accum_eq]

theorem Valid.right (h : g.Valid) (hi : i < g.n) (hj : j < g.n) :
    get width (g.credit i) j = bias + g.r * (shift * shift) +
      ∑ k : Fin g.r, read (g.u k) i * read (g.u k) j := by
  have hr := h.rows
  have hc : bias + g.r * (shift * shift) + g.r * (factorMask * factorMask) < base width := by
    unfold bias shift factorMask base width
    omega
  have hc' : bias + g.r * (shift * shift) < base width := by omega
  have hr' : g.r * (factorMask * factorMask) < base width := by omega
  unfold credit dot
  rw [get_add (fits_const (by decide) hc') (accum_fits (h.dot_fits hi) hr') hc hj,
    get_const (by decide) hj hc', get_accum (h.dot_fits hi) hr' hj]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hl := Nat.mul_le_mul_right factorMask (h.factors k k.isLt i hi)
  simp only [read_eq]
  rw [get_scale (h.factors k k.isLt)
    (hl.trans_lt (show factorMask * factorMask < base width by decide)) hj]

noncomputable section

/-- Signed value of one matrix entry. -/
def value (g : Gram) (i j : ℕ) : ℝ := (read (g.mat i) j : ℝ) - bias

/-- Signed coordinate of one square factor. -/
def coord (g : Gram) (k i : ℕ) : ℝ := (read (g.u k) i : ℝ) - shift

theorem Valid.factor (h : g.Valid) (hi : i < g.n) (hj : j < g.n) :
    g.value i j = ∑ k : Fin g.r, g.coord k i * g.coord k j := by
  have eq := h.left hi hj
  rw [h.eqn i hi, h.right hi hj, singleSum, singleSum, accum_eq, accum_eq] at eq
  have eq' := congrArg Nat.cast (α := ℕ) (β := ℝ) eq
  push_cast at eq'
  simp only [value, coord, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Any assignment of random flags to coordinates gives a nonnegative
average on two independent flags. -/
theorem Valid.square {V : Type} [Fintype V] (h : g.Valid) (p : Law V)
    (f : V → ℕ) (hf : ∀ x, f x < g.n) :
    0 ≤ p.avg (fun x ↦ p.avg fun y ↦ g.value (f x) (f y)) := by
  simp only [h.factor (hf _) (hf _), Law.avg_sum]
  apply Finset.sum_nonneg
  intro k _
  simpa only [one_mul] using p.square (fun x ↦ g.coord k (f x)) (by norm_num : (0:ℝ) ≤ 1)

end

end Gram
end DirectedTriangle
