module
public import DirectedTriangle.Stage
public import DirectedTriangle.Maps
public import DirectedTriangle.Gram

/-! # Recover a full score by six exact sums before upper comparison -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle.Census.Slices

open Lanes (get get_add)
open Rows (term_fits gather_bound swap_fits gather_fits)

/-- Recover equality before the upper comparison. -/
private theorem gather_eq {G : Graph (Fin 6)} {s : Part} (hs : s.Correct) {w z t : ℕ}
    {v : Fin 5 → Fin 6} {y : Fin 6}
    (h : every (s.rows.checkedAt w) 120 = true)
    (hv : Matches G v (edge w)) (ht : t < 120) (hz : z < 243)
    (hy : Column G (v ∘ order ⟨t,ht⟩) y z) :
    (∑ i : Fin (t+1), (s.score G).tuple (Fin.snoc (v ∘ order ⟨i, by omega⟩) y)) =
      (get radix (s.rows.gather w t) z : ℝ) - ((t:ℝ)+1)*rowBias := by
  have term (j : ℕ) (hj : j < 120) {a : ℕ} (ha : a < 243)
      (hc : Column G (v ∘ order ⟨j,hj⟩) y a) :
      (s.score G).tuple (Fin.snoc (v ∘ order ⟨j,hj⟩) y) =
        (get radix (s.rows.termAt w j) a : ℝ) - rowBias := by
    have he := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (every_spec h j hj)).1
    rw [Score.snoc]
    exact ((hs G _ _ (prefix_perm ⟨j,hj⟩ hv).norm he.1 y a ha hc).offset_eq ha he.2).symm
  induction t generalizing z with
  | zero => simpa [Rows.gather] using term 0 ht hz hy
  | succ t ih =>
    have a := term _ ht hz hy
    have u := slide_all (q := changeAt (t+1)) (Nat.mod_lt _ (by decide)) hz
    have b := ih (by omega) u.bound (column_prev (by omega) hz hy)
    have hm := gather_bound ht
    rw [Nat.succ_mul, Nat.add_comm _ rowLimit] at hm
    rw [Rows.gather, get_add (term_fits h ht)
      (swap_fits (t+1) (gather_fits h (by omega : t < 120))) hm hz, u.swap,
      Nat.cast_add, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    linarith

def intact (k : ℕ) (s : Part) (i : ℕ) :=
  every (s.rows.checkedAt (level5.get (parent (del5 k i)))) 120

def slice (k : ℕ) (s : Part) (i : ℕ) :=
  let a := del5 k i
  Gram.read (s.rows.gather (level5.get (parent a)) 119) (columnId a)

/-- Recover the unrounded score for any matched representative. -/
theorem exact_orbit {G : Graph (Fin 6)} {k : ℕ} (hk : k < level6.size)
    (hm : Matches G id (edge (level6.get k)))
    {s : Part} (hs : s.Correct) (ok : every (intact k s) 6 = true) :
    Law.orbit (s.score G).tuple id = (total (slice k s) 6 : ℝ) - 720 * rowBias := by
  have H (i : Fin 6) := peel_sound (n := 5) (l := i) hm
    (maps5 k hk i i.isLt)
  choose σ he using fun i ↦ (H i).2.2
  rw [Law.orbit_last _ _ σ (fun i ↦ (he i).1), total_cast]
  have e : (720 : ℝ) * rowBias = ∑ _ : Fin 6, (120 : ℝ) * rowBias := by
    simp
    ring
  rw [e, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let a := del5 k i
  let v : Fin 5 → Fin 6 := fun j ↦ σ i j.castSucc
  have m := (he i).2.2
  have hv : Matches G v (edge (level5.get (parent a))) := by
    intro j k
    simpa [v, a, extend, j.isLt.ne, k.isLt.ne] using m j.castSucc k.castSucc
  have hc : Column G v i (columnId a) := by
    intro j
    constructor
    · simpa [v, a, extend, j.isLt.ne, show σ i 5 = i from (he i).1] using m j.castSucc (Fin.last 5)
    · simpa [v, a, extend, j.isLt.ne, show σ i 5 = i from (he i).1] using m (Fin.last 5) j.castSucc
  have h := gather_eq hs (every_spec ok i i.isLt) hv (by decide : 119 < 120)
    (show columnId a < 243 from (H i).2.1) (y := i) (by rw [order_last]; exact hc)
  change Law.orbit (fun u : Fin 5 → Fin 6 ↦ (s.score G).tuple (Fin.snoc u i)) v = _
  rw [Law.orbit, ← order_all.sum_comp (fun τ ↦ (s.score G).tuple (Fin.snoc (v ∘ τ) i)),
    slice, Gram.read_eq]
  rw [show ((119 : ℕ) : ℝ) + 1 = 120 by norm_num] at h
  exact h

def row (s : Part) (k z : ℕ) :=
  Gram.read (s.rows.gather (level5.get k) 119) z

def checks (s : Part) (k : ℕ) :=
  every (s.rows.checkedAt (level5.get k)) 120

end DirectedTriangle.Census.Slices
