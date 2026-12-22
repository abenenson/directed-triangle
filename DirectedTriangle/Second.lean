module
public import DirectedTriangle.Exclusion
public import DirectedTriangle.Product
public import DirectedTriangle.DensityBound
public import DirectedTriangle.DensityChecks
public import DirectedTriangle.SecondChecks

/-! # The two-stage supremum bound and ordered missing pairs -/

@[expose] public section
namespace DirectedTriangle

/-- The fixed working degree bounds the supremum with room to spare. -/
theorem second_sharp : cStar < 337498997 / 1000000000 := by
  refine strict_of_exclusion (d := Density.degree) (by norm_num [Density.degree]) ?_
  intro V fv nv G h
  exact Second.law_exclusion Density.verified Second.verified G (Law.uniform V) h

/-- The original two-stage bound. -/
theorem second_bound : cStar < 337499 / 1000000 :=
  second_sharp.trans (by norm_num)

/-- The smaller-order prior is now available at every cutoff. -/
theorem second_minimal : ∀ n, Minimal Density.degree n :=
  Second.all_orders Density.verified Second.verified

variable {V : Type} [Fintype V] {G : Graph V}

/-- Quantitative lower bound on the probability of neither arc, including ties. -/
theorem density_probability {p : Law V} (hf : ∀ i, Density.params.t ≤ p.mass (G.arc i))
    (bounds : ∀ U, p.Bounds G U Density.params.b Density.params.α) :
    Density.ceiling + Density.bonus ≤ p.holes G (fun _ ↦ True) :=
  Density.probability_of_check Density.verified hf bounds

variable {s : Finset V} {w : V → ℝ} {k : ℝ}

/-- Ordered off-diagonal missing mass, using arbitrary chain lengths. -/
theorem missing_coarse (hw : Supported s w) (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ out G w i) :
    66 / 25 * k^2 ≤ missing G w :=
  Density.coarse_of_check Density.verified second_minimal hw hk hf

/-- Retaining the density margin gives a strict bound at every order. -/
theorem missing_strict (hw : Supported s w) (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ out G w i) :
    1321 / 500 * k^2 < missing G w :=
  Density.strict_of_check Density.verified second_minimal hw hk hf

/-- Ordered missing pairs with the full density bonus and vanishing collision error. -/
theorem missing_full (hw : Supported s w) (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ out G w i) :
    Density.coefficient * k^2 ≤ missing G w :=
  Density.full_of_check Density.verified second_minimal hw hk hf

/-- Strict decimal consequence for positive floors. -/
theorem missing_sharp (hw : Supported s w) (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ out G w i) :
    2642004 / 1000000 * k^2 < missing G w :=
  (mul_lt_mul_of_pos_right Density.coefficient_range.1 (by positivity : 0 < k^2)).trans_le
    (missing_full hw hk hf)

/-- Probability estimate using the affine comparison, with ties included. -/
theorem density_affine {p : Law V} (hf : ∀ i, Density.params.t ≤ p.mass (G.arc i))
    (bounds : ∀ U, p.Bounds G U Density.params.b Density.params.α) :
    Density.affineCoefficient * Density.params.t^2 ≤ p.holes G (fun _ ↦ True) :=
  Density.affine_probability Density.verified hf bounds

private theorem affine_bound (hw : Supported s w) (hk : 0 < k)
    (hf : ∀ i ∈ s, k ≤ out G w i) :
    Density.affineCoefficient * k^2 ≤ missing G w :=
  Density.affine_of_check Density.verified second_minimal hw hk hf

/-- The diagonal cost can be restricted to the vertices below the requested floor. -/
theorem missing_deficit {l : ℝ} (hw : Supported s w) (hl : 0 ≤ l)
    (hf : ∀ i ∈ s, l ≤ out G w i + w i / 3) :
    Density.affineCoefficient * l^2 ≤ missing G w + 3 * ∑ i ∈ s, (max (l - out G w i) 0)^2 :=
  deficit_of_missing (fun h k f ↦ affine_bound h k f) hw hl hf

/-- The full affine coefficient is strict for finite positive-floor instances. -/
theorem missing_affine (hw : Supported s w) (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ out G w i) :
    Density.affineCoefficient * k^2 < missing G w :=
  strict_of_missing (fun h k f ↦ affine_bound h k f)
    (lt_trans (by norm_num) Density.affineCoefficient_range.1) hw hk hf

/-- Strict decimal consequence of the affine comparison. -/
theorem missing_decimal (hw : Supported s w) (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ out G w i) :
    2642083 / 1000000 * k^2 < missing G w :=
  (mul_lt_mul_of_pos_right Density.affineCoefficient_range.1 (by positivity : 0 < k^2)).trans
    (missing_affine hw hk hf)

end DirectedTriangle
