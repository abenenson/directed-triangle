module
public import DirectedTriangle.Local

/-! # Exact regularization by splitting vertices

Each original cell is split according to independent retention bits indexed
by source cells. This implements trimming for arbitrary real weights. Zero
mass copies can be retained because every copy in a cell has the same degree.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

variable {V W : Type}

namespace Graph

/-- A subgraph of a blow-up, with the projection back to original cells. -/
structure Lift (G : Graph V) (H : Graph W) (π : W → V) : Prop where
  restore : ∀ ⦃x y⦄, H.arc x y → G.arc (π x) (π y)

/-- The induced orientation on a tuple, allowing repetitions. -/
def draw (G : Graph V) (v : W → V) : Graph W where
  arc i j := G.arc (v i) (v j)
  asymm := fun ⦃_ _⦄ h ↦ G.asymm h
  triangle := fun ⦃_ _ _⦄ h a ↦ G.triangle h a

variable (G : Graph V)

/-- Keep the arc to a copy exactly when its bit for the source cell is set. -/
def trim : Graph (V × (V → Bool)) where
  arc x y := G.arc x.1 y.1 ∧ y.2 x.1 = true
  asymm := fun ⦃_ _⦄ a b ↦ G.asymm a.1 b.1
  triangle := fun ⦃_ _ _⦄ a b c ↦ G.triangle a.1 b.1 c.1

theorem trim_lift : G.Lift G.trim Prod.fst := ⟨fun ⦃_ _⦄ a ↦ a.1⟩

end Graph

namespace Law

variable [Fintype V]

/-- Independent Bernoulli factors. -/
def coin (q : V → ℝ) (i : V) (b : Bool) : ℝ := if b then q i else 1 - q i

theorem coin_total (q : V → ℝ) : (∑ f : V → Bool, ∏ i, coin q i (f i)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ ↦ Bool) (coin q)]
  simp [coin]

theorem coin_mass (q : V → ℝ) (x : V) :
    (∑ f : V → Bool, (∏ i, coin q i (f i)) * ind (f x = true)) = q x := by
  let g (i : V) (b : Bool) := coin q i b * (if i = x then ind (b = true) else 1)
  calc
    _ = ∑ f : V → Bool, ∏ i, g i (f i) := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [g, Finset.prod_mul_distrib]
      simp
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum (κ := fun _ ↦ Bool) g).symm
    _ = q x := by
      rw [Finset.prod_eq_single_of_mem x (Finset.mem_univ x)]
      · simp [g, coin, ind]
      · intro i _ h
        simp [g, coin, h]

variable (p : Law V) (G : Graph V)

/-- Split each atom using the retention vector. -/
def splitLaw (q : V → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) : Law (V × (V → Bool)) where
  weight x := p.weight x.1 * ∏ i, coin q i (x.2 i)
  nonneg x := by
    apply mul_nonneg (p.nonneg _)
    apply Finset.prod_nonneg
    intro i _
    unfold coin
    split
    · exact (hq i).1
    · exact sub_nonneg.mpr (hq i).2
  total := by
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, coin_total, p.total]

theorem split_degree (q : V → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (x : V × (V → Bool)) :
    (p.splitLaw q hq).mass (G.trim.arc x) = p.mass (G.arc x.1) * q x.1 := by
  simp only [mass, avg, splitLaw, Graph.trim, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : G.arc x.1 i
  · simp only [hi, true_and, mul_assoc, ← Finset.mul_sum, coin_mass]
    simp [ind]
  · simp [hi, ind]

/-- A real-valued degree floor becomes exact on a finite trimmed blow-up. -/
theorem regularize {d : ℝ} (hd : 0 < d) (h : ∀ i, d ≤ p.mass (G.arc i)) :
    ∃ μ : Law (V × (V → Bool)), ∀ x, μ.mass (G.trim.arc x) = d := by
  let q (i : V) := d / p.mass (G.arc i)
  have hp (i : V) := hd.trans_le (h i)
  have hq (i : V) : q i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hd.le (hp i).le, (div_le_one (hp i)).mpr (h i)⟩
  refine ⟨p.splitLaw q hq, fun x ↦ ?_⟩
  rw [split_degree]
  exact mul_div_cancel₀ _ (hp x.1).ne'

end Law

namespace Graph.Lift

variable {G : Graph V} {H : Graph W} {π : W → V}
    (L : G.Lift H π) {I : Type} (F : Upset I) (v : I → W)

include L in
/-- If the inside meets every cell, its envelope covers every copy.
The two-step walk uses restored arcs, even if trimming deleted one. -/
theorem full (pred : ∀ x, ∃ y, G.arc y x)
    (cover : ∀ i, ∃ x, F.inside v H x ∧ π x = i) :
    ∀ y, F.envelope v H y := by
  intro y
  obtain ⟨i, hi⟩ := pred (π y)
  obtain ⟨x, hx, rfl⟩ := cover i
  exact F.mono (fun _ a b ↦ G.triangle (L.restore a) hi (L.restore b)) hx

include L in
/-- A bit common to every generator excludes the entire cell of that root. -/
theorem omits_root {i : I} (common : ∀ A, F.hit A → i ∈ A) :
    ¬ ∃ x, F.inside v H x ∧ π x = π (v i) := by
  rintro ⟨x, hx, he⟩
  have a : G.arc (π (v i)) (π x) := L.restore (common _ hx)
  rw [he] at a
  exact G.loopless _ a

end Graph.Lift
end DirectedTriangle
