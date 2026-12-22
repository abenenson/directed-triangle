import DirectedTriangle
open DirectedTriangle
open scoped Classical

example {V : Type} (G : Graph V) (v : Fin 6 → V) :
    ∃ (k : ℕ) (_ : k < 6583) (σ : Equiv.Perm (Fin 6)),
      ∀ i j : Fin 6, Census.edge (Census.level6.get k) i j = true ↔
        G.arc (v (σ i)) (v (σ j)) :=
  Census.six G v

example {V : Type} [Fintype V] (G : Graph V) (p : Law V) (d : ℝ)
    (hd : 0 < d) (h : ∀ x, d ≤ p.mass (G.arc x)) :
    ∃ μ : Law (V × (V → Bool)), ∀ x, μ.mass (G.trim.arc x) = d :=
  p.regularize G hd h

-- The zero column on the empty prefix cannot be rejected as a triangle.
example : Census.test Census.level6 5 0 0 (2 ^ 31) = false := by decide +kernel

-- A table with no children cannot cover the first extension.
example : Census.row ⟨0, fun _ ↦ 0⟩ 1 0 (Census.cert1 0) = false := by decide +kernel

-- Mapping every position to zero is not a permutation.
example : Census.test Census.level6 5 0 0 0 = false := by decide +kernel

-- A digon is not asymmetric. A cyclic triangle violates the second condition.
example {V : Type} (G : Graph V) (i j : V) (a : G.arc i j) : ¬G.arc j i := G.asymm a
example {V : Type} (G : Graph V) (i j k : V) (a : G.arc i j) (b : G.arc j k) :
    ¬G.arc k i := G.triangle a b

-- Every image may coincide.
example {V : Type} (G : Graph V) (x : V) :
    ∃ k < 6583, ∀ i j : Fin 6, Census.edge (Census.level6.get k) i j = false := by
  obtain ⟨k, hk, σ, h⟩ := Census.six G (fun _ ↦ x)
  refine ⟨k, hk, fun i j ↦ ?_⟩
  simpa [G.loopless] using h i j

-- Spell out the supremum independently of the bundled graph structure.
private def attainable (r : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (A : V → V → Prop),
    (∀ i j, A i j → ¬A j i) ∧ (∀ i j k, A i j → A j k → ¬A k i) ∧
    r = ((Finset.univ.inf' Finset.univ_nonempty fun i ↦
      (Finset.univ.filter (A i)).card : ℕ) : ℝ) / Fintype.card V

example : cStar = sSup {r | attainable r} := by
  unfold cStar
  congr 1
  ext r
  constructor
  · rintro ⟨V, f, n, G, rfl⟩
    exact ⟨V, f, n, G.arc, fun _ _ h ↦ G.asymm h, fun _ _ _ h k ↦ G.triangle h k, rfl⟩
  · rintro ⟨V, f, n, A, a, t, rfl⟩
    exact ⟨V, f, n, ⟨A, fun i j ↦ a i j, fun i j k ↦ t i j k⟩, rfl⟩

example : cStar < 337899 / 1000000 := first_bound
example : cStar < 337499 / 1000000 := second_bound

-- In the density test, positive filters and signed degree require care.
example : Gate.allows Density.params 1 (.positive 0) = false := by decide +kernel
example : (Singles.mk (fun _ ↦ 0) (fun _ ↦ [])).test Density.params 0 = false := by
  decide +kernel

-- Strict terminal negativity rejects equality, including the zero score.
example : Census.terminal Census.del5 (fun _ _ ↦ 7) 7 0 = false := by decide +kernel

-- A degree floor alone does not permit a negative multiple of degree.
example : (Singles.mk (fun _ ↦ 0) (fun _ ↦ [])).test ⟨1, 1, 1, false⟩ 0 = false := by
  decide +kernel

-- Bad witness, missing nesting, and a purported common root.
example : Family.witness ([[1]] : Family 5) 0 0 = false := by decide +kernel
example : (Inner.mk [[1]] 1 1).nested [[0]] = false := by decide +kernel
example : (Inner.mk [[0], [1]] 0 0).check [[0], [1]] 0 = false := by decide +kernel

-- Wrong filter bit and a positive filter without exact degree.
example : Gate.allows First.params 1 (.negative 0) = false := by decide +kernel
example : Gate.allows ⟨1, 1, 1, false⟩ 1 (.positive 0) = false := by decide +kernel

-- Change one entry of a zero Gram matrix, keeping its factor fixed.
example : (Gram.mk 1 1 (fun _ ↦ Gram.shift) (fun _ ↦ Gram.bias)).check = true := by
  decide +kernel
example : (Gram.mk 1 1 (fun _ ↦ Gram.shift) (fun _ ↦ Gram.bias+1)).check = false := by
  decide +kernel

-- Overflowing a packed digit must be rejected.
example : (Vec.mk 0 0 (2^190)).safe = false := by decide +kernel

-- A repeated draw counts as a hole, unlike an off-diagonal missing pair.
private def singletonGraph : Graph Unit := ⟨fun _ _ ↦ False, by simp, by simp⟩
example : ratio singletonGraph = 0 := by simp [ratio, singletonGraph]
example : missing singletonGraph (fun _ ↦ 1) = 0 := by simp [missing, ind]
example : (Law.uniform Unit).holes singletonGraph (fun _ ↦ True) = 1 := by
  simp [Law.holes, Law.mass, singletonGraph, ind]

-- A transitive triple is admissible.
example : Graph (Fin 3) :=
  ⟨(· < ·), fun _ _ h ↦ lt_asymm h, fun _ _ _ a b ↦ lt_asymm (lt_trans a b)⟩

private def cycleFour : Graph (Fin 4) where
  arc i j := i + 1 = j
  asymm := by decide +kernel
  triangle := by decide +kernel

-- Each of the two opposite pairs occurs in both orders.
example : missing cycleFour (fun _ ↦ 1) = 4 := by
  norm_num [missing, Fin.sum_univ_succ, ind, cycleFour]

-- Importing the whole library leaves these identifiers available to clients.
def hexPage := 1
def gramData := 2
example : hexPage + gramData = 3 := rfl

example : cStar < 33789898 / 100000000 := first_sharp
example : cStar < 337498997 / 1000000000 := second_sharp

-- State the weighted conclusion with both sums, including their index order.
example {V : Type} [Fintype V] (G : Graph V) (s : Finset V) (w : V → ℝ) (k : ℝ)
    (hs : s.Nonempty) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, i ∉ s → w i = 0)
    (hk : 0 < k) (hf : ∀ i ∈ s, k ≤ ∑ j, w j * (if G.arc i j then 1 else 0)) :
    1321 / 500 * k^2 <
      ∑ i, w i * ∑ j, w j * (if i ≠ j ∧ ¬G.arc i j ∧ ¬G.arc j i then 1 else 0) := by
  have h := missing_strict (G := G) ⟨hs, hw, hz⟩ hk hf
  convert h using 1
  unfold missing ind
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) ?_
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (w j * ·) ?_
  split_ifs <;> rfl

example {V : Type} [Fintype V] [Nonempty V] (G : Graph V)
    (hn : Fintype.card V ≤ 83) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (Finset.univ.filter (G.arc i)).card) <
      (Fintype.card V + 2) / 3 :=
  G.rounding_bound (through_83 hn)

example {V : Type} [Fintype V] [Nonempty V] (R : V → V → Prop) (hl : ∀ i, ¬ R i i)
    (hn : Fintype.card V ≤ 83)
    (hf : ∀ i, (Fintype.card V + 2) / 3 ≤ (Finset.univ.filter (R i)).card) :
    (∃ i j, i ≠ j ∧ R i j ∧ R j i) ∨ ∃ i j k, R i j ∧ R j k ∧ R k i :=
  short_cycle R hl (through_83 hn) hf

-- Strictness at the full coefficient and at the rounded value.
example {V : Type} [Fintype V] {G : Graph V} {s : Finset V}
    {w : V → ℝ} {k : ℝ} (hw : Supported s w) (hk : 0 < k)
    (hf : ∀ i ∈ s, k ≤ out G w i) :
    Density.affineCoefficient * k^2 < missing G w ∧
    2642083 / 1000000 * k^2 < missing G w :=
  ⟨missing_affine hw hk hf, missing_decimal hw hk hf⟩

example {V : Type} [Fintype V] {G : Graph V} {s : Finset V} {w : V → ℝ}
    {l : ℝ} (hw : Supported s w) (hl : 0 ≤ l)
    (hf : ∀ i ∈ s, l ≤ out G w i + w i / 3) :
    Density.affineCoefficient * l^2 ≤ missing G w + 3 * ∑ i ∈ s, (max (l - out G w i) 0)^2 :=
  missing_deficit hw hl hf

example {V : Type} [Fintype V] [Nonempty V] (G : Graph V) :
    let n : ℝ := Fintype.card V
    let C := Density.affineCoefficient
    3*n*C / (3*n-C) * (G.minOut : ℝ)^2 ≤ missing G (fun _ ↦ 1) :=
  G.unit_optimized
