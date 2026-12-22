module
public import DirectedTriangle.Encode

/-! # Packed permutation sums

Each prefix order supplies a row of 243 signed scores shifted by the
same constant. The partial sum is always expressed in the coordinates
of the most recently added order.
-/

@[expose] public section
namespace DirectedTriangle.Census
open Lanes (Fits get get_add fits_of_mask)

def rowBias := 2^180
def rowLimit := 2^181-1

/-- Proposed scores and local verification, keyed by the labelled prefix. -/
structure Rows where
  value : ℕ → ℕ
  check : ℕ → Bool

namespace Rows

variable (r : Rows)

def termAt (w t : ℕ) := r.value (relabel w t)

def checkedAt (w t : ℕ) : Bool :=
  r.check (relabel w t) &&
    (r.termAt w t &&& (rowLimit * Lanes.ones radix 243)) == r.termAt w t

def gather (w : ℕ) : ℕ → ℕ
  | 0 => r.termAt w 0
  | t+1 => r.termAt w (t+1) + swapRow (changeAt (t+1)) (gather w t)

/-- The census high bit excludes impossible columns. All other columns
require the exact signed comparison after subtracting the offsets. -/
def upperCheck (b : ℕ → ℕ → ℕ) (k : ℕ) : Bool :=
  every (r.checkedAt (level5.get k)) 120 &&
    every (fun z ↦ cert5 k z ≥ 2^31 ||
      Gram.read (r.gather (level5.get k) 119) z + 2^190 ≤ b k z + 120*rowBias) 243

variable {r} {t w z : ℕ}

theorem term_fits (h : every (r.checkedAt w) 120 = true) (ht : t < 120) :
    Fits radix 243 (r.termAt w t) rowLimit :=
  fits_of_mask (by decide) (by decide)
    (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (every_spec h t ht)).2)

theorem gather_bound (ht : t < 120) : (t+1)*rowLimit < Lanes.base radix := by
  unfold rowLimit Lanes.base radix
  omega

theorem swap_fits (t : ℕ) {m x : ℕ} (h : Fits radix 243 x m) :
    Fits radix 243 (swapRow (changeAt t) x) m := by
  intro j hj
  have s := slide_all (q := changeAt t) (Nat.mod_lt _ (by decide)) hj
  rw [s.swap]
  exact h _ s.bound

theorem gather_fits (h : every (r.checkedAt w) 120 = true) (ht : t < 120) :
    Fits radix 243 (r.gather w t) ((t+1)*rowLimit) := by
  induction t with
  | zero => simpa [gather] using term_fits h ht
  | succ t ih =>
    have hm := gather_bound ht
    rw [Nat.succ_mul, Nat.add_comm _ rowLimit] at hm ⊢
    exact (term_fits h ht).add (swap_fits (t+1) (ih (by omega))) hm

variable {V : Type} {G : Graph V} {v : Fin 5 → V} {y : V} {f : (Fin 6 → V) → ℝ}

/-- The semantic obligation for one labelled row, only on realizable columns. -/
def Sound (r : Rows) (G : Graph V) (f : (Fin 6 → V) → ℝ) : Prop :=
  ∀ w, r.check w = true → ∀ v : Fin 5 → V, Matches G v (edge w) →
    ∀ y z, z < 243 → Column G v y z →
      f (Fin.snoc v y) ≤ (get radix (r.value w) z : ℝ) - rowBias

theorem gather_sound (hr : r.Sound G f) (h : every (r.checkedAt w) 120 = true)
    (hv : Matches G v (edge w)) (ht : t < 120) (hz : z < 243)
    (hy : Column G (v ∘ order ⟨t,ht⟩) y z) :
    (∑ i : Fin (t+1), f (Fin.snoc (v ∘ order ⟨i, by omega⟩) y)) ≤
      (get radix (r.gather w t) z : ℝ) - ((t:ℝ)+1)*rowBias := by
  induction t generalizing z with
  | zero =>
    have a := hr _ (Bool.and_eq_true_iff.mp (every_spec h 0 ht)).1 _
      (prefix_perm ⟨0,ht⟩ hv) y z hz hy
    simpa [gather, termAt] using a
  | succ t ih =>
    have a := hr _ (Bool.and_eq_true_iff.mp (every_spec h _ ht)).1 _
      (prefix_perm ⟨_,ht⟩ hv) y z hz hy
    have s := slide_all (q := changeAt (t+1)) (Nat.mod_lt _ (by decide)) hz
    have b := ih (by omega) s.bound (column_prev (by omega) hz hy)
    have hm := gather_bound ht
    rw [Nat.succ_mul, Nat.add_comm _ rowLimit] at hm
    rw [gather, get_add (term_fits h ht)
      (swap_fits (t+1) (gather_fits h (by omega : t < 120))) hm hz, s.swap,
      Nat.cast_add, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, termAt]
    linarith

theorem possible {k : ℕ} {u : Fin 6 → V} (hk : k < level5.size) (hz : z < 243)
    (h : Matches G u (extend 5 (level5.get k) z)) : ¬ cert5 k z ≥ 2^31 := by
  intro hc
  have hv : test level6 5 (level5.get k) z (cert5 k z) = true :=
    every_spec (every_spec pass317 k hk) z hz
  rw [test, ite_eq_left hc] at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨hi,hj⟩,a⟩,b⟩,c⟩ := hv
  let i : Fin 6 := ⟨(cert5 k z / 8) % 8, by omega⟩
  let j : Fin 6 := ⟨cert5 k z % 8, by omega⟩
  have d := (h i j).mp (by simp [extend, i, j, hi.ne, hj.ne, a])
  have e := (h j (Fin.last 5)).mp (by simp [extend, j, hj.ne, c])
  have g := (h (Fin.last 5) i).mp (by simp [extend, i, hi.ne, b])
  exact G.triangle d e g

theorem majorize {b : ℕ → ℕ → ℕ} (hr : r.Sound G f)
    (check : ∀ k < level5.size, r.upperCheck b k = true) :
    Majorizes G f (2^190) b := by
  intro k hk z hz u hm
  let v : Fin 5 → V := fun j ↦ u j.castSucc
  let y := u (Fin.last 5)
  have hv : Matches G v (edge (level5.get k)) := by
    intro i j
    simpa [v, extend, i.isLt.ne, j.isLt.ne] using hm i.castSucc j.castSucc
  have hc : Column G v y z := by
    intro i
    constructor
    · simpa [v, y, extend, i.isLt.ne] using hm i.castSucc (Fin.last 5)
    · simpa [v, y, extend, i.isLt.ne] using hm (Fin.last 5) i.castSucc
  have h := Bool.and_eq_true_iff.mp (check k hk)
  have ha := gather_sound hr h.1 hv (by decide : 119 < 120) hz
    (y := y) (by rw [order_last]; exact hc)
  have he := every_spec h.2 z hz
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at he
  have hl := he.resolve_left (possible hk hz hm)
  rw [Gram.read_eq] at hl
  have hle := Nat.cast_le (α := ℝ) |>.mpr hl
  rw [show Gram.width = radix from rfl] at hle
  push_cast at hle
  change Law.orbit (fun a : Fin 5 → V ↦ f (Fin.snoc a y)) v ≤ _
  rw [Law.orbit, ← order_all.sum_comp (fun σ ↦ f (Fin.snoc (v ∘ σ) y))]
  apply ha.trans
  push_cast
  linarith

end Rows
end DirectedTriangle.Census
