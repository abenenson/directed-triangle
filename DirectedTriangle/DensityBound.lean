module
public import DirectedTriangle.Auxiliary
public import DirectedTriangle.Affine

/-! # A quantitative missing-probability bound and arbitrary chain lengths -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle.Density

open Census
variable {V : Type} [Fintype V] {G : Graph V} {p : Law V}

/-- The retained comparison margin in probability units. -/
def bonus : ℝ := densityMargin / (720 * (multiplier : ℝ) * scale)

theorem objective_mean :
    (objective.score G).mean p =
      (multiplier : ℝ) * scale * (ceiling - p.holes G (fun _ ↦ True)) := by
  unfold Score.mean objective
  simp only [Law.avg_const, Law.avg_mul, Law.avg_sub, Law.holes, Law.mass, true_and]
  norm_num [intercept, scale, ceiling, multiplier]
  ring

/-- No assumption on the missing probability is needed. The objective is the
only term of the density score whose expectation might be negative. -/
theorem probability_of_check (check : ∀ k < 317, verify k = true)
    (hf : ∀ i, params.t ≤ p.mass (G.arc i))
    (bounds : ∀ U, p.Bounds G U params.b params.α) :
    ceiling + bonus ≤ p.holes G (fun _ ↦ True) := by
  have hc := context hf bounds
  have test : ∀ k < level5.size, score.rows.upperCheck DensityUpper k = true := check
  have ht := Part.checked G test
  have he := density_mean p (Rows.majorize (correct.sound G) test)
  rw [Score.mean_eq, score, Part.mean_add, Part.mean_add, objective_mean] at he
  have ho := ordinary_positive G p hc ht.left.left
  have hw := Predictor.wide_part_positive predictors params hc bounds ht.left.right
  norm_num [bonus, multiplier, scale, densityMargin] at he ⊢
  linarith

/-- Coefficient obtained by keeping the dependence on the missing count. -/
def affineCoefficient : ℝ :=
  444398045759572614514760223183872 / 168199872912209734352223517600425

theorem affineCoefficient_eq :
    let B : ℝ := 720 * multiplier * scale
    affineCoefficient =
      (20*B*ceiling + 21780*10^42) / ((20*B + 7065*10^42)*params.t^2) := by
  norm_num [affineCoefficient, ceiling, params, Stage.t, multiplier, scale]

theorem affineCoefficient_range :
    2642083 / 1000000 < affineCoefficient ∧ affineCoefficient < 2642084 / 1000000 := by
  norm_num [affineCoefficient]

/-- Rearrange the affine slack before passing to chains. -/
theorem affine_probability (check : ∀ k < 317, verify k = true)
    (hf : ∀ i, params.t ≤ p.mass (G.arc i))
    (bounds : ∀ U, p.Bounds G U params.b params.α) :
    affineCoefficient * params.t^2 ≤ p.holes G (fun _ ↦ True) := by
  have hc := context hf bounds
  have test : ∀ k < level5.size, score.rows.upperCheck DensityUpper k = true := check
  have ht := Part.checked G test
  have he := affine_mean p (Rows.majorize (correct.sound G) test)
  rw [Score.mean_eq, score, Part.mean_add, Part.mean_add, objective_mean] at he
  have ho := ordinary_positive G p hc ht.left.left
  have hw := Predictor.wide_part_positive predictors params hc bounds ht.left.right
  norm_num [affineCoefficient, params, Stage.t, ceiling, multiplier, scale] at he hw ⊢
  linarith

variable {g : ℝ}

/-- At every positive chain length only collisions within a single copy cost anything.
The earlier exclusion supplies the initial estimates on the whole original graph. -/
theorem affine_core_comparison [Nonempty V] {x : V → ℝ} (h : Core g G x)
    (hg : g ≤ 2643 / 1000) (check : ∀ k < 317, verify k = true)
    (hm : Minimal degree (Fintype.card V + 1)) (L : ℕ) [NeZero L] :
    affineCoefficient * params.t^2 ≤ params.t^2 * g + 1 / L := by
  have ht : 0 < params.t := by norm_num [params, Stage.t]
  have fit : params.t * (∑ i, x i) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (h.mass_lt_five hg).le ht.le).trans (by norm_num [params, Stage.t])
  let q := paddedLaw h.nonneg ht fit
  have init : Prior V (Fintype.card V + 1) degree params.α :=
    initial_prior hm (by norm_num [degree]) (by norm_num [params, Stage.α])
      (by norm_num [params, Stage.α, degree])
  have ctrl := (init.controls (Nat.lt_succ_self _) (d := params.b)
    (by norm_num [degree, params, Stage.b]) G).pad (by norm_num [params, Stage.b])
  have bnd := fun U ↦ (q.chain L).chain_bounds G.pad L U params.alpha_nonneg ctrl
  have floor := q.chain_degree G.pad L (h.toUnitFloor.pad_floor ht fit)
  refine (affine_probability check floor bnd).trans ((q.chain_holes G.pad L).trans ?_)
  unfold q
  rw [padded_missing]
  exact add_le_add (mul_le_mul_of_nonneg_left h.low (sq_nonneg _)) le_rfl

/-- At every positive chain length only collisions within a single copy cost anything.
The earlier exclusion supplies the initial estimates on the whole original graph. -/
theorem core_comparison [Nonempty V] {x : V → ℝ} (h : Core g G x)
    (hg : g ≤ 2643 / 1000) (check : ∀ k < 317, verify k = true)
    (hm : Minimal degree (Fintype.card V + 1)) (L : ℕ) [NeZero L] :
    ceiling + bonus ≤ params.t^2 * g + 1 / L := by
  refine le_trans ?_ (affine_core_comparison h hg check hm L)
  norm_num [affineCoefficient, params, Stage.t, ceiling, bonus, multiplier, scale, densityMargin]

/-- The coefficient without the bonus follows by taking the chain sufficiently long. -/
theorem coarse_of_check (check : ∀ k < 317, verify k = true) (hm : ∀ n, Minimal degree n)
    {s : Finset V} {w : V → ℝ} {k : ℝ} (hw : Supported s w) (hk : 0 < k)
    (hf : ∀ i ∈ s, k ≤ out G w i) :
    66 / 25 * k^2 ≤ missing G w := by
  by_contra! bad
  let r := missing G w / k^2
  have hr : r < 66 / 25 := (div_lt_iff₀ (by positivity)).mpr bad
  have he : missing G w ≤ r * k^2 := le_of_eq (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨W, fw, nw, _, H, x, h⟩ := core_exists (low_of_small_missing hw hk hf he)
  have gap : 0 < ceiling - params.t^2 * r := by
    norm_num [ceiling, params, Stage.t]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt gap
  have cmp := core_comparison h (by linarith) check (hm _) (n + 1)
  have hb : 0 ≤ bonus := by unfold bonus; positivity
  push_cast at cmp
  linarith

/-- A fixed length suffices even at equality because the retained bonus is larger
than the increase in the main term plus the collision allowance. -/
theorem strict_of_check (check : ∀ k < 317, verify k = true) (hm : ∀ n, Minimal degree n)
    {s : Finset V} {w : V → ℝ} {k : ℝ} (hw : Supported s w) (hk : 0 < k)
    (hf : ∀ i ∈ s, k ≤ out G w i) :
    1321 / 500 * k^2 < missing G w := by
  by_contra! bad
  obtain ⟨W, fw, nw, _, H, x, h⟩ := core_exists (low_of_small_missing hw hk hf bad)
  have cmp := core_comparison h (by norm_num) check (hm _) 10000000
  norm_num [ceiling, bonus, params, Stage.t, multiplier, scale, densityMargin] at cmp

/-- The entire retained margin, in ordered missing pairs per squared unit of out-weight. -/
def coefficient : ℝ := 66 / 25 + bonus / params.t^2

theorem coefficient_range :
    2642004 / 1000000 < coefficient ∧ coefficient < 2642005 / 1000000 := by
  norm_num [coefficient, bonus, params, Stage.t, multiplier, scale, densityMargin]

/-- A strict deficit at the full coefficient survives some finite chain length. -/
theorem full_of_check (check : ∀ k < 317, verify k = true) (hm : ∀ n, Minimal degree n)
    {s : Finset V} {w : V → ℝ} {k : ℝ} (hw : Supported s w) (hk : 0 < k)
    (hf : ∀ i ∈ s, k ≤ out G w i) :
    coefficient * k^2 ≤ missing G w := by
  by_contra! bad
  let r := missing G w / k^2
  have hr : r < coefficient := (div_lt_iff₀ (by positivity)).mpr bad
  have he : missing G w ≤ r * k^2 := le_of_eq (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨W, fw, nw, _, H, x, h⟩ := core_exists (low_of_small_missing hw hk hf he)
  have gap : 0 < ceiling + bonus - params.t^2 * r := by
    norm_num [ceiling, coefficient, params, Stage.t] at hr ⊢
    linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt gap
  have cmp := core_comparison h (by linarith [coefficient_range.2]) check (hm _) (n + 1)
  push_cast at cmp
  linarith

/-- A strict deficit at the full affine coefficient survives some finite chain length. -/
theorem affine_of_check (check : ∀ k < 317, verify k = true) (hm : ∀ n, Minimal degree n)
    {s : Finset V} {w : V → ℝ} {k : ℝ} (hw : Supported s w) (hk : 0 < k)
    (hf : ∀ i ∈ s, k ≤ out G w i) :
    affineCoefficient * k^2 ≤ missing G w := by
  by_contra! bad
  let r := missing G w / k^2
  have hr : r < affineCoefficient := (div_lt_iff₀ (by positivity)).mpr bad
  have he : missing G w ≤ r * k^2 := le_of_eq (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨W, fw, nw, _, H, x, h⟩ := core_exists (low_of_small_missing hw hk hf he)
  have gap : 0 < affineCoefficient * params.t^2 - params.t^2 * r := by
    norm_num [params, Stage.t] at hr ⊢
    linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt gap
  have cmp := affine_core_comparison h (by linarith [affineCoefficient_range.2]) check (hm _) (n + 1)
  push_cast at cmp
  linarith

end DirectedTriangle.Density
