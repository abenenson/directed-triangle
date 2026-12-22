module
public import DirectedTriangle.DensityMargin
public import DirectedTriangle.Draw

/-! # Density slack as an affine function of the number of missing position pairs -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle.Census

/-- Count unordered pairs of distinct positions, even if they carry the same vertex. -/
def blanks (w : ℕ) : ℕ :=
  total (fun i ↦ total (fun j ↦ if i < j ∧ ¬edge w i j ∧ ¬edge w j i then 1 else 0) 6) 6

/-- Exact magnitude of the largest terminal density sum, after bias removal. -/
def tight : ℕ := 1018387304474937730648789498916057666944000000

def affineTest (k : ℕ) : Bool :=
  let t := densityTotal k
  Nat.ble (20*t + 21780*10^42) (120*2^190 + 471*10^42*blanks (level6.get k)) &&
    Nat.ble (t + tight) (6*2^190)

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

private theorem block0 : run affineTest 0 256 = true := by decide +kernel
private theorem block1 : run affineTest 256 256 = true := by decide +kernel
private theorem block2 : run affineTest 512 256 = true := by decide +kernel
private theorem block3 : run affineTest 768 256 = true := by decide +kernel
private theorem block4 : run affineTest 1024 256 = true := by decide +kernel
private theorem block5 : run affineTest 1280 256 = true := by decide +kernel
private theorem block6 : run affineTest 1536 256 = true := by decide +kernel
private theorem block7 : run affineTest 1792 256 = true := by decide +kernel
private theorem block8 : run affineTest 2048 256 = true := by decide +kernel
private theorem block9 : run affineTest 2304 256 = true := by decide +kernel
private theorem block10 : run affineTest 2560 256 = true := by decide +kernel
private theorem block11 : run affineTest 2816 256 = true := by decide +kernel
private theorem block12 : run affineTest 3072 256 = true := by decide +kernel
private theorem block13 : run affineTest 3328 256 = true := by decide +kernel
private theorem block14 : run affineTest 3584 256 = true := by decide +kernel
private theorem block15 : run affineTest 3840 256 = true := by decide +kernel
private theorem block16 : run affineTest 4096 256 = true := by decide +kernel
private theorem block17 : run affineTest 4352 256 = true := by decide +kernel
private theorem block18 : run affineTest 4608 256 = true := by decide +kernel
private theorem block19 : run affineTest 4864 256 = true := by decide +kernel
private theorem block20 : run affineTest 5120 256 = true := by decide +kernel
private theorem block21 : run affineTest 5376 256 = true := by decide +kernel
private theorem block22 : run affineTest 5632 256 = true := by decide +kernel
private theorem block23 : run affineTest 5888 256 = true := by decide +kernel
private theorem block24 : run affineTest 6144 256 = true := by decide +kernel
private theorem block25 : run affineTest 6400 183 = true := by decide +kernel

private theorem blocks : Segment affineTest 0 6583 :=
  (merge (merge (merge
    (merge (merge (merge
    (merge (merge (merge
    (merge (merge (merge
    (merge (merge (merge
    (merge (merge (merge
    (merge (merge (merge
    (merge (merge (merge
    (merge (Segment.mk block0)
    (Segment.mk block1))
    (Segment.mk block2))
    (Segment.mk block3))
    (Segment.mk block4))
    (Segment.mk block5))
    (Segment.mk block6))
    (Segment.mk block7))
    (Segment.mk block8))
    (Segment.mk block9))
    (Segment.mk block10))
    (Segment.mk block11))
    (Segment.mk block12))
    (Segment.mk block13))
    (Segment.mk block14))
    (Segment.mk block15))
    (Segment.mk block16))
    (Segment.mk block17))
    (Segment.mk block18))
    (Segment.mk block19))
    (Segment.mk block20))
    (Segment.mk block21))
    (Segment.mk block22))
    (Segment.mk block23))
    (Segment.mk block24))
    (Segment.mk block25))

/-- Both the tilted comparison and the best constant comparison use the same entries. -/
theorem affine_slack (k : ℕ) (hk : k < level6.size) :
    20*densityTotal k + 21780*10^42 ≤ 120*2^190 + 471*10^42*blanks (level6.get k) ∧
      densityTotal k + tight ≤ 6*2^190 := by
  simpa only [affineTest, Bool.and_eq_true, Nat.ble_eq] using run_spec blocks.proof k hk


set_option maxHeartbeats 400000
set_option maxRecDepth 1024

variable {V : Type} {G : Graph V}

/-- Ordered count, with the six diagonal positions removed. -/
def twiceBlanks (G : Graph V) (v : Fin 6 → V) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ind (¬G.arc (v i) (v j) ∧ ¬G.arc (v j) (v i))

theorem blanks_eq {w : ℕ} {v : Fin 6 → V} (hv : Matches G v (edge w)) :
    twiceBlanks G v = 2 * (blanks w : ℝ) := by
  let a (i j : Fin 6) := ind (i < j ∧ ¬G.arc (v i) (v j) ∧ ¬G.arc (v j) (v i))
  have h : (blanks w : ℝ) = ∑ i, ∑ j, a i j := by
    simp only [blanks, total_cast]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [a, ind, hv i j, hv j i, apply_ite Nat.cast]
  rw [h, two_mul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [a, h, h.ne, h.not_gt, ind]
  · simp [a, ind]
  · simp [a, h, h.ne', h.not_gt, ind, and_comm]

theorem twiceBlanks_perm (G : Graph V) (v : Fin 6 → V) (σ : Equiv.Perm (Fin 6)) :
    twiceBlanks G (v ∘ σ) = twiceBlanks G v := by
  unfold twiceBlanks
  rw [← Equiv.sum_comp σ (fun i ↦ ∑ j, if i = j then (0 : ℝ) else
    ind (¬G.arc (v i) (v j) ∧ ¬G.arc (v j) (v i)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp σ (fun j ↦ if σ i = j then (0 : ℝ) else
    ind (¬G.arc (v (σ i)) (v j) ∧ ¬G.arc (v j) (v (σ i))))]
  simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The sampled vertices need not be distinct. Only the labels must differ. -/
theorem twiceBlanks_mean [Fintype V] (G : Graph V) (p : Law V) :
    (p.iid (Fin 6)).avg (twiceBlanks G) = 30 * p.holes G (fun _ ↦ True) := by
  let f : Score V := fun a b _ _ _ _ ↦ ind (¬G.arc a b ∧ ¬G.arc b a)
  have e (i j : Fin 6) (h : i ≠ j) :
      (p.iid (Fin 6)).avg (fun v ↦ ind (¬G.arc (v i) (v j) ∧ ¬G.arc (v j) (v i))) =
        p.holes G (fun _ ↦ True) := by
    let a := Equiv.swap 0 i
    have ha : a 0 = i := Equiv.swap_apply_left _ _
    have hi : i ≠ a 1 := by rw [← ha]; exact a.injective.ne (by decide)
    let σ := a.trans (Equiv.swap (a 1) j)
    have h0 : σ 0 = i := by
      simp only [σ, Equiv.trans_apply, ha, Equiv.swap_apply_of_ne_of_ne hi h]
    have h1 : σ 1 = j := Equiv.swap_apply_left _ _
    have t := p.exchange σ f.tuple
    rw [Score.mean_eq] at t
    simpa only [Score.tuple, Function.comp_apply, h0, h1, f, Score.mean, Law.avg_const,
      Law.holes, Law.mass, true_and] using t
  let c := p.holes G (fun _ ↦ True)
  have q (i j : Fin 6) :
      (p.iid (Fin 6)).avg (fun v ↦ if i = j then 0 else
        ind (¬G.arc (v i) (v j) ∧ ¬G.arc (v j) (v i))) = c - (if j = i then c else 0) := by
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h, e i j h, c]
  unfold twiceBlanks
  simp only [Law.avg_sum, q, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, c]
  push_cast
  ring

variable {f : (Fin 6 → V) → ℝ}

/-- Before averaging, each missing pair relaxes the required slack by 471/20 units. -/
theorem affine_orbit (hb : Majorizes G f (2^190) DensityUpper)
    {k : ℕ} (hk : k < level6.size) {v : Fin 6 → V} (hv : Matches G v (edge (level6.get k))) :
    40 * Law.orbit f v + 43560 * 10^42 ≤ 471 * 10^42 * twiceBlanks G v := by
  have H (i : Fin 6) := peel_sound (n := 5) (l := i) hv (maps5 k hk i i.isLt)
  choose σ he using fun i ↦ (H i).2.2
  have b : Law.orbit f v ≤ (densityTotal k : ℝ) - 6 * ((2^190 : ℕ) : ℝ) := by
    rw [Law.orbit_last f v σ (fun i ↦ (he i).1), densityTotal, total_cast]
    refine le_trans (Finset.sum_le_sum
      (g := fun i : Fin 6 ↦ (DensityUpper (parent (del5 k i)) (columnId (del5 k i)) : ℝ) -
        ((2^190 : ℕ) : ℝ)) (fun i _ ↦ ?_)) ?_
    · have le := hb _ (H i).1 _ (H i).2.1 _ (he i).2.2
      simp only [Function.comp_apply, (he i).1] at le
      exact le
    · simp [Finset.sum_sub_distrib]
  have t := Nat.cast_le (α := ℝ) |>.mpr (affine_slack k hk).1
  rw [blanks_eq hv]
  push_cast at t b
  linarith

/-- Expected slack, in the original integer units. -/
theorem affine_mean [Fintype V] (p : Law V) (hb : Majorizes G f (2^190) DensityUpper) :
    20 * 720 * (p.iid (Fin 6)).avg f + 21780 * 10^42 ≤
      7065 * 10^42 * p.holes G (fun _ ↦ True) := by
  have h : (p.iid (Fin 6)).avg (fun v ↦ 40 * Law.orbit f v + 43560 * 10^42) ≤
      (p.iid (Fin 6)).avg (fun v ↦ 471 * 10^42 * twiceBlanks G v) := by
    apply Law.avg_mono
    intro v
    obtain ⟨k, hk, σ, hv⟩ := six G v
    rw [← Law.orbit_perm f v σ, ← twiceBlanks_perm G v σ]
    exact affine_orbit hb hk hv
  rw [Law.avg_add, Law.avg_mul, Law.avg_const, Law.avg_mul, twiceBlanks_mean] at h
  unfold Law.orbit at h
  rw [Law.avg_sum] at h
  simp only [Law.exchange, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [show Nat.factorial 6 = 720 by decide] at h
  push_cast at h
  linarith

end DirectedTriangle.Census
