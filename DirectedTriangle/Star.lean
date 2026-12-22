module
public import DirectedTriangle.Slices
public import DirectedTriangle.Affine
public import DirectedTriangle.DensityChecks
public import DirectedTriangle.Chain
public import DirectedTriangle.Draw
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-! # Six-position star moment for the padded law

`source_degree` gives the exact out-weight of each copy. The initial segment
in `source_tail` supplies the lower bound used by `padded_star`.
`Law.source_moment` counts all copies and `source_tendsto` takes their limit.
`Density.star_obstruction` shows that adding either centered test alone
strictly worsens the tight uniform upper bound in `Density.uniform_score`.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

variable {V : Type}

/-- Indicator of the five ordered arcs out of the first position. -/
def star (G : Graph V) : Score V := fun a b c d x y ↦
  ind (G.arc a b) * (ind (G.arc a c) * (ind (G.arc a d) * (ind (G.arc a x) * ind (G.arc a y))))

variable [Fintype V] (G : Graph V)

/-- Independence after fixing the center turns the star test into a fifth moment. -/
theorem star_moment (p : Law V) :
    (p.iid (Fin 6)).avg (star G).tuple = p.avg fun a ↦ (p.mass (G.arc a)) ^ 5 := by
  rw [Score.mean_eq]
  unfold Score.mean star
  simp only [Law.avg_mul, Law.avg_mul_right]
  congr 1
  funext a
  unfold Law.mass
  ring

namespace Law

variable (p : Law (Option V)) {L : ℕ} [NeZero L]

theorem source_mass (S : Finset (Fin L)) :
    (p.chain L).mass (fun x ↦ x.1 = none ∧ x.2 ∈ S) =
      S.card * p.weight none / L := by
  unfold mass avg
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp [chain, uniform, ind, div_eq_mul_inv, mul_assoc]

/-- Each preceding source copy and the current copy cost one share of the source mass. -/
theorem source_degree (i : Fin L) :
    (p.chain L).mass ((G.pad.chain L).arc (none, i)) =
      1 - (i.val + 1 : ℝ) * p.weight none / L := by
  have hm := p.source_mass (Finset.Iic i)
  rw [Fin.card_Iic, Nat.cast_add, Nat.cast_one] at hm
  rw [← hm, eq_sub_iff_add_eq, mass, mass, ← avg_add, ← (p.chain L).avg_const 1]
  congr 1
  funext x
  rcases x with ⟨_ | a, j⟩
  · rcases lt_or_ge i j with h | h
    · simp [Graph.chain, Graph.pad, ind, h, h.not_ge]
    · simp [Graph.chain, Graph.pad, ind, h, h.not_gt]
  · simp [Graph.chain, Graph.pad, ind]

/-- The first floor(L/(20s)) copies of the source have out-weight at least 19/20. -/
theorem source_tail (L : ℕ) [NeZero L] (hs : 1 / 20 < p.weight none) :
    ∃ m : Fin L, m.val = ⌊(L : ℝ) / 20 / p.weight none⌋₊ ∧
      1 / 20 - 1 / (L : ℝ) ≤ (p.chain L).mass (fun x ↦ x.1 = none ∧ x.2 ∈ Finset.Iio m) ∧
      ∀ i < m, 19 / 20 ≤ (p.chain L).mass ((G.pad.chain L).arc (none, i)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hp : 0 < p.weight none := by linarith
  have hu : p.weight none ≤ 1 := by
    rw [← p.total]
    exact Finset.single_le_sum (f := p.weight) (fun i _ ↦ p.nonneg i) (Finset.mem_univ _)
  let n := ⌊(L : ℝ) / 20 / p.weight none⌋₊
  have hn : (n : ℝ) * p.weight none ≤ (L : ℝ) / 20 :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hl : (L : ℝ) / 20 < ((n : ℝ) + 1) * p.weight none :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hlt : n < L := by
    have : (n : ℝ) * p.weight none < (L : ℝ) * p.weight none :=
      hn.trans_lt (by nlinarith)
    exact_mod_cast (lt_of_mul_lt_mul_right this hp.le)
  let m : Fin L := ⟨n, hlt⟩
  refine ⟨m, rfl, ?_, ?_⟩
  · rw [source_mass, Fin.card_Iio]
    change _ ≤ (n : ℝ) * p.weight none / L
    field_simp
    nlinarith
  · intro i hi
    rw [source_degree]
    have e : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n from hi)
    have h := (mul_le_mul_of_nonneg_right e hp.le).trans hn
    field_simp
    nlinarith

theorem chain_star (L : ℕ) [NeZero L] (hs : 1 / 20 < p.weight none) :
    (1 / 20 - 1 / (L : ℝ)) * (19 / 20)^5 ≤
      ((p.chain L).iid (Fin 6)).avg (star (G.pad.chain L)).tuple := by
  obtain ⟨m, _, hm, hd⟩ := p.source_tail G L hs
  refine (mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ (19/20)^5)).trans ?_
  rw [star_moment, mass, ← avg_mul_right]
  apply avg_mono
  rintro ⟨a,i⟩
  by_cases h : a = none ∧ i ∈ Finset.Iio m
  · obtain ⟨rfl, hi⟩ := h
    simp only [ind, hi, and_self, ite_true, one_mul]
    exact pow_le_pow_left₀ (by norm_num) (hd i (Finset.mem_Iio.mp hi)) 5
  · simp only [ind, ite_eq_right h, zero_mul]
    exact pow_nonneg ((p.chain L).mass_nonneg _) _

end Law

/-- The padded law supports a six-position test in addition to the density score.
The constant comes from the source tail at the working scale t = 9099/50000. -/
theorem padded_star {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : ∑ i, x i < 5)
    (L : ℕ) [NeZero L] :
    let p := paddedLaw hx (by norm_num : (0:ℝ) < 9099/50000) (by linarith)
    901 / 10000 < p.weight none ∧
    0 ≤ ((p.chain L).iid (Fin 6)).avg (fun v ↦
      (star (G.pad.chain L)).tuple v - (1 / 20 - 1 / (L : ℝ)) * (19 / 20)^5) := by
  intro p
  have hs : 901 / 10000 < p.weight none := by
    change 901 / 10000 < 1 - 9099 / 50000 * ∑ i, x i
    linarith
  refine ⟨hs, ?_⟩
  rw [Law.avg_sub, Law.avg_const]
  exact sub_nonneg.mpr (p.chain_star G L (by linarith))

/-- Contribution of the entire source chain, using the right endpoints. -/
def sourceSum (s : ℝ) (L : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, s / L * (1 - ((i : ℝ) + 1) * (s / L))^5

/-- The limiting contribution of a source of mass s. -/
def sourceLimit (s : ℝ) : ℝ := (1 - (1-s)^6) / 6

private theorem sixth_support {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a^6 - b^6) / 6 ≤ (a-b) * a^5 := by
  have h : 0 ≤ (a-b)^2 * (5*a^4 + 4*a^3*b + 3*a^2*b^2 + 2*a*b^3 + b^4) := by
    positivity
  linarith

/-- The two endpoint sums bracket the integral at every positive length. -/
theorem source_bounds {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (L : ℕ) [NeZero L] :
    sourceLimit s - 1 / L ≤ sourceSum s L ∧ sourceSum s L ≤ sourceLimit s := by
  let d := s / L
  let f (i : ℕ) := 1 - (i : ℝ) * d
  have hd : 0 ≤ d := by unfold d; positivity
  have hf : f L = 1 - s := by
    unfold f d
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))]
  have h0 : f 0 = 1 := by simp [f]
  have hn (i : ℕ) (hi : i ≤ L) : 0 ≤ f i := by
    have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hd
    unfold f at hf ⊢
    linarith
  have step (i : ℕ) : f i - f (i+1) = d := by unfold f; push_cast; ring
  have telesc (n : ℕ) :
      ∑ i ∈ Finset.range L, (f i ^ n - f (i+1) ^ n) = 1 - (1-s)^n := by
    rw [Finset.sum_range_sub' (fun i ↦ f i ^ n), hf, h0, one_pow]
  have bound (i : ℕ) (hi : i ∈ Finset.range L) :
      d * f (i+1)^5 ≤ (f i ^ 6 - f (i+1)^6) / 6 ∧
      (f i ^ 6 - f (i+1)^6) / 6 ≤ d * f i^5 := by
    have h := Finset.mem_range.mp hi
    have a := hn i h.le
    have b := hn (i+1) h
    rw [← step i]
    exact ⟨by linarith [sixth_support b a], sixth_support a b⟩
  have low := Finset.sum_le_sum (fun i hi ↦ (bound i hi).1)
  have high := Finset.sum_le_sum (fun i hi ↦ (bound i hi).2)
  rw [← Finset.sum_div, telesc] at low high
  have diff := congrArg (fun x ↦ d * x) (telesc 5)
  simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_one] at diff
  have small : d ≤ 1 / L := div_le_div_of_nonneg_right hu (by positivity)
  have rem : 0 ≤ d * (1-s)^5 := mul_nonneg hd (pow_nonneg (by linarith) _)
  have he : sourceSum s L = ∑ i ∈ Finset.range L, d * f (i+1)^5 := by
    simp [sourceSum, d, f]
  rw [he, sourceLimit]
  exact ⟨by linarith, low⟩

open Filter Topology

/-- All source copies together converge to the sixth-power expression. -/
theorem source_tendsto {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    Tendsto (sourceSum s) atTop (𝓝 (sourceLimit s)) := by
  have h : Tendsto (fun n : ℕ ↦ sourceLimit s - 1 / (n : ℝ)) atTop (𝓝 (sourceLimit s)) := by
    simpa using (tendsto_const_nhds (x := sourceLimit s)).sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : NeZero n := ⟨hn.ne'⟩
    exact (source_bounds hs hu n).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : NeZero n := ⟨hn.ne'⟩
    exact (source_bounds hs hu n).2

/-- Exact contribution to the fifth moment from centers in the source chain. -/
theorem Law.source_moment (p : Law (Option V)) (L : ℕ) [NeZero L] :
    (p.chain L).avg (fun a ↦ ind (a.1 = none) *
      (p.chain L).mass ((G.pad.chain L).arc a) ^ 5) = sourceSum (p.weight none) L := by
  rw [avg, Fintype.sum_prod_type, Fintype.sum_option, sourceSum, ← Fin.sum_univ_eq_sum_range]
  simp only [ind, reduceCtorEq, ite_false, ite_true, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, one_mul, source_degree]
  apply Finset.sum_congr rfl
  intro i _
  simp [chain, uniform, div_eq_mul_inv, mul_assoc]

/-- The remaining centers contribute nonnegative terms. -/
theorem Law.source_le_star (p : Law (Option V)) (L : ℕ) [NeZero L] :
    sourceSum (p.weight none) L ≤
      ((p.chain L).iid (Fin 6)).avg (star (G.pad.chain L)).tuple := by
  rw [← p.source_moment G, star_moment]
  apply avg_mono
  intro a
  apply mul_le_of_le_one_left (pow_nonneg ((p.chain L).mass_nonneg _) _)
  unfold ind; split <;> norm_num

/-- The full star is at least the limiting source contribution less one collision term. -/
theorem padded_star_full {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : ∑ i, x i < 5)
    (L : ℕ) [NeZero L] :
    let p := paddedLaw hx (by norm_num : (0:ℝ) < 9099/50000) (by linarith)
    sourceLimit (901 / 10000) - 1 / L ≤
      ((p.chain L).iid (Fin 6)).avg (star (G.pad.chain L)).tuple := by
  intro p
  have hs : 901 / 10000 < p.weight none := (padded_star G hx hm L).1
  have hu : p.weight none ≤ 1 := by
    rw [← p.total]
    exact Finset.single_le_sum (f := p.weight) (fun i _ ↦ p.nonneg i) (Finset.mem_univ _)
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_left hs.le 1) 6
  refine le_trans ?_ (((source_bounds (p.nonneg none) hu L).1).trans (p.source_le_star G L))
  unfold sourceLimit
  linarith

/-- Numerical location of the limiting lower bound. -/
theorem sourceLimit_range :
    72084 / 1000000 < sourceLimit (901/10000) ∧
    sourceLimit (901/10000) < 72085 / 1000000 := by
  norm_num [sourceLimit]


namespace Density

open Census Census.Slices

/-- The limiting row for constant slack. Vertex zero points to every other vertex. -/
def fan : Graph (Fin 6) where
  arc i j := edge 106500693 i j = true
  asymm := by decide +kernel
  triangle := by decide +kernel

theorem fan_word : level6.get 4654 = 106500693 ∧
    Matches fan id (edge (level6.get 4654)) ∧ blanks (level6.get 4654) = 3 ∧
    densityTotal 4654 + tight = 6*2^190 := by
  unfold Matches fan
  decide +kernel

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

private theorem slice205_242 : checks score 205 = true ∧
    row score 205 242 = 183899463474738173540948489092706830019975525068048261120 := by
  decide +kernel

private theorem slice316_52 : checks score 316 = true ∧
    row score 316 52 = 183899464284260433074072270525488493521932858415760261120 := by
  decide +kernel

private theorem slice134_199 : checks score 134 = true ∧
    row score 134 199 = 183899470799802434352401054510253924141811000884080261120 := by
  decide +kernel

private theorem slice258_106 : checks score 258 = true ∧
    row score 258 106 = 183899463396060490154551255631846457742990919967792261120 := by
  decide +kernel

private theorem slice240_190 : checks score 240 = true ∧
    row score 240 190 = 183899462933265022340152972396504075531107840792592261120 := by
  decide +kernel

private theorem slice316_145 : checks score 316 = true ∧
    row score 316 145 = 183899464534295037251408879660774041748757965176976261120 := by
  decide +kernel

/-- The actual score attains the bound. Upper entries alone would not prove this. -/
theorem fan_total : Law.orbit (score.score fan).tuple id = -(tight : ℝ) := by
  have ok : every (intact 4654 score) 6 = true := by
    change (checks score 316 && (checks score 240 &&
      (checks score 258 && (checks score 134 &&
      (checks score 316 && (checks score 205 && true)))))) = true
    rw [slice205_242.1,
      slice316_52.1,
      slice134_199.1,
      slice258_106.1,
      slice240_190.1]
    rfl
  rw [exact_orbit (by decide) fan_word.2.1 correct ok]
  have e (s : Part) : total (slice 4654 s) 6 =
      row s 316 145 +
      row s 240 190 +
      row s 258 106 +
      row s 134 199 +
      row s 316 52 +
      row s 205 242 := by
    change 0 + row s 205 242 + row s 316 52 + row s 134 199 +
      row s 258 106 + row s 240 190 + row s 316 145 = _
    ring
  rw [e, slice205_242.2,
    slice316_52.2,
    slice134_199.2,
    slice258_106.2,
    slice240_190.2,
    slice316_145.2]
  norm_num [tight, rowBias]

/-- Every density orbit is bounded by the value attained on the fan. -/
theorem uniform_score {X : Type} (H : Graph X) (v : Fin 6 → X) :
    Law.orbit (score.score H).tuple v ≤ Law.orbit (score.score fan).tuple id := by
  have test : ∀ k < level5.size, score.rows.upperCheck DensityUpper k = true := verified
  have hb := Rows.majorize (correct.sound H) test
  obtain ⟨k,hk,τ,hv⟩ := six H v
  rw [fan_total, ← Law.orbit_perm _ v τ]
  have H (i : Fin 6) := peel_sound (n := 5) (l := i) hv (maps5 k hk i i.isLt)
  choose σ he using fun i ↦ (H i).2.2
  rw [Law.orbit_last _ _ σ (fun i ↦ (he i).1)]
  refine le_trans (Finset.sum_le_sum
    (g := fun i : Fin 6 ↦ (DensityUpper (parent (del5 k i)) (columnId (del5 k i)) : ℝ) -
      ((2^190 : ℕ) : ℝ)) (fun i _ ↦ ?_)) ?_
  · have le := hb _ (H i).1 _ (H i).2.1 _ (he i).2.2
    simp only [Function.comp_apply, (he i).1] at le
    exact le
  · have ht := Nat.cast_le (α := ℝ) |>.mpr ((affine_slack k hk).2)
    unfold densityTotal at ht
    rw [Nat.cast_add, total_cast, Nat.cast_mul] at ht
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith

private theorem fan_center (σ : Equiv.Perm (Fin 6)) :
    (star fan).tuple (id ∘ σ) = ind (σ 0 = 0) := by
  have a : ∀ i : Fin 6, i ≠ 0 → fan.arc 0 i := by unfold fan; decide +kernel
  have e (i : Fin 6) : ¬fan.arc i 0 := by
    by_cases h : i = 0
    · exact h ▸ fan.loopless 0
    · exact fan.asymm (a i h)
  simp only [Score.tuple, star, Function.comp_apply, id_eq]
  by_cases h : σ 0 = 0
  · have b (i : Fin 6) (hi : i ≠ 0) := a (σ i) (h ▸ σ.injective.ne hi)
    simp [h, ind, b 1 (by decide), b 2 (by decide), b 3 (by decide),
      b 4 (by decide), b 5 (by decide)]
  · obtain ⟨i,hi⟩ := σ.surjective 0
    have f : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
    rcases f i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [ind]

/-- Exactly one of the six possible centers works, with all tail orders. -/
theorem fan_stars : Law.orbit (star fan).tuple id = 120 := by
  unfold Law.orbit
  simp only [fan_center]
  have e (i : Fin 6) : ∑ σ : Equiv.Perm (Fin 6), ind (σ i = 0) =
      ∑ σ : Equiv.Perm (Fin 6), ind (σ 0 = 0) := by
    simpa [Equiv.Perm.mul_apply] using
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 i)) (fun σ ↦ ind (σ 0 = 0))
  have h (σ : Equiv.Perm (Fin 6)) : ∑ i, ind (σ i = 0) = 1 := by
    rw [Equiv.sum_comp σ (fun i ↦ ind (i = 0))]
    norm_num [ind, Fin.sum_univ_succ]
  have u : ∑ i, ∑ σ : Equiv.Perm (Fin 6), ind (σ i = 0) = 720 := by
    rw [Finset.sum_comm]
    simp [h, Fintype.card_perm, Nat.factorial]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at u
  push_cast at u
  linarith

/-- A centered star added to the density score with no other changes. -/
def withStar (a b : ℝ) (H : Graph V) (v : Fin 6 → V) :=
  (score.score H).tuple v + a * ((star H).tuple v - b)

theorem star_increment (a b : ℝ) :
    Law.orbit (withStar a b fan) id = -(tight : ℝ) + a * (120 - 720*b) := by
  rw [← fan_total, ← fan_stars]
  simp only [Law.orbit, withStar, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]

/-- Either finite centering worsens the best uniform margin at every positive weight. -/
theorem star_obstruction (L : ℕ) [NeZero L] {a : ℝ} (ha : 0 < a) :
    -(tight : ℝ) < Law.orbit (withStar a ((1/20 - 1/(L:ℝ)) * (19/20)^5) fan) id ∧
    -(tight : ℝ) < Law.orbit (withStar a (sourceLimit (901/10000) - 1/L) fan) id := by
  rw [star_increment, star_increment]
  have hl : (0 : ℝ) ≤ 1 / L := by positivity
  constructor <;> apply lt_add_of_pos_right <;> apply mul_pos ha <;> linarith [sourceLimit_range.2]

end Density

end DirectedTriangle
