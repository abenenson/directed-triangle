module
public import DirectedTriangle.Padding

/-! # Finite transitive blow-up for the density test

Aggregate on the last selected copy in each cell to transfer the floor.
Distinct copies in the same cell are comparable. Thus the only new
contribution to the missing probability comes from identical draws.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle
variable {V : Type} [Fintype V] (G : Graph V) (n : ℕ)

def Graph.chain : Graph (V × Fin n) where
  arc x y := G.arc x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)
  asymm := by
    rintro ⟨x,i⟩ ⟨y,j⟩ (a|⟨a,h⟩) (b|⟨b,k⟩) <;> dsimp at *
    · exact G.asymm a b
    · subst y; exact G.loopless _ a
    · subst y; exact G.loopless _ b
    · exact lt_asymm h k
  triangle := by
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩ (a|⟨a,h⟩) (b|⟨b,l⟩) (d|⟨d,r⟩) <;> dsimp at *
    · exact G.triangle a b d
    · subst z; exact G.asymm a b
    · subst z; exact G.asymm a d
    · subst z; subst y; exact G.loopless _ a
    · subst y; exact G.asymm b d
    · subst y; subst z; exact G.loopless _ b
    · subst y; subst z; exact G.loopless _ d
    · exact lt_asymm (lt_trans h l) r

namespace Law
variable (q : Law (V × Fin n)) (U : V × Fin n → Prop)

theorem chain_floor {k : ℝ} (h : q.Floor (G.chain n) U k) :
    ∀ i ∈ cells Prod.fst U, k ≤ out G (q.aggregate Prod.fst U) i := by
  intro i hi
  obtain ⟨⟨j,a⟩, ha, rfl⟩ := (mem_cells Prod.fst U).mp hi
  let s := Finset.univ.filter fun b ↦ U (j,b)
  have hs : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have hm := (Finset.mem_filter.mp (s.max'_mem hs)).2
  unfold out
  rw [aggregate_sum]
  apply (h _ hm).trans
  apply q.avg_mono
  rintro ⟨i,b⟩
  rw [show ind (U (i,b)) * ind (G.arc j i) = ind (U (i,b) ∧ G.arc j i) by
    by_cases t : U (i,b) <;> simp [ind, t]]
  apply ind_mono
  rintro ⟨hu,he|⟨e,hb⟩⟩
  · exact ⟨hu,he⟩
  · change j = i at e
    subst i
    exact False.elim ((not_lt_of_ge (Finset.le_max' s b
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))) hb)

theorem chain_missing :
    missing G (q.aggregate Prod.fst U) ≤ q.holes (G.chain n) U := by
  unfold missing
  rw [aggregate_sum]
  apply q.avg_mono
  intro x
  rw [aggregate_sum, ← avg_mul]
  apply q.avg_mono
  intro y
  by_cases h : U x ∧ U y ∧ x.1 ≠ y.1 ∧ ¬G.arc x.1 y.1 ∧ ¬G.arc y.1 x.1
  · obtain ⟨hx, hy, hn, ha, hb⟩ := h
    have a : ¬(G.chain n).arc x y := fun e ↦ e.elim ha (fun e ↦ hn e.1)
    have b : ¬(G.chain n).arc y x := fun e ↦ e.elim hb (fun e ↦ hn e.1.symm)
    simp [ind, hx, hy, hn, ha, hb, a, b]
  · have hz : ind (U x) * (ind (U y) *
        ind (x.1 ≠ y.1 ∧ ¬G.arc x.1 y.1 ∧ ¬G.arc y.1 x.1)) = 0 := by
      by_cases hx : U x <;> by_cases hy : U y <;> simp_all [ind]
    rw [hz]
    exact ind_nonneg _

theorem chain_bounds {b α : ℝ} (ha : 0 ≤ α) (ctrl : Controls G b α) :
    q.Bounds (G.chain n) U b α where
  degree k hne h := by
    rw [← q.aggregate_total Prod.fst U]
    exact ctrl.degree _ _ k (q.aggregate_supported _ U hne) (q.chain_floor G n U h)
  hole k hk hne h :=
    (ctrl.hole _ _ k (q.aggregate_supported _ U hne) (q.chain_floor G n U h) hk).trans
      (mul_le_mul_of_nonneg_left (q.chain_missing G n U) ha)

variable (p : Law V) [NeZero n]

def chain : Law (V × Fin n) where
  weight x := p.weight x.1 * (uniform (Fin n)).weight x.2
  nonneg x := mul_nonneg (p.nonneg x.1) ((uniform _).nonneg x.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Law.total, mul_one]

theorem chain_avg (f : V → ℝ) :
    (p.chain n).avg (fun x ↦ f x.1) = p.avg f := by
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [chain, ← Finset.sum_mul, ← Finset.mul_sum, Law.total, mul_one]

theorem chain_degree {t : ℝ} (hf : ∀ i, t ≤ p.mass (G.arc i)) (x : V × Fin n) :
    t ≤ (p.chain n).mass ((G.chain n).arc x) := by
  apply (hf x.1).trans
  unfold mass
  rw [← p.chain_avg n]
  exact (p.chain n).avg_mono fun _ ↦ ind_mono Or.inl

theorem chain_collision (x : V × Fin n) :
    (p.chain n).mass (fun y ↦ y = x) ≤ 1 / n := by
  have hp : p.weight x.1 ≤ 1 := by
    rw [← p.total]
    exact Finset.single_le_sum (f := p.weight) (fun i _ ↦ p.nonneg i) (Finset.mem_univ _)
  simpa [mass, avg, ind, chain, uniform, one_div] using
    mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ (n : ℝ)⁻¹ by positivity)

theorem chain_holes :
    (p.chain n).holes (G.chain n) (fun _ ↦ True) ≤ missing G p.weight + 1 / n := by
  let R := fun i j ↦ i ≠ j ∧ ¬G.arc i j ∧ ¬G.arc j i
  change _ ≤ p.avg (fun i ↦ p.mass (R i)) + 1 / n
  rw [← p.chain_avg n, ← (p.chain n).avg_const (1 / n : ℝ), ← avg_add]
  apply avg_mono
  intro x
  have e : p.mass (R x.1) = (p.chain n).mass (fun y ↦ R x.1 y.1) :=
    (p.chain_avg n (fun j ↦ ind (R x.1 j))).symm
  rw [e]
  apply le_trans _ (add_le_add le_rfl (p.chain_collision n x))
  apply le_trans _ ((p.chain n).mass_union _ _)
  apply mass_mono
  rintro y ⟨_,_,ha,hb⟩
  by_cases h : x.1 = y.1
  · right
    exact Prod.ext h.symm (le_antisymm
      (le_of_not_gt (fun hl ↦ ha (.inr ⟨h,hl⟩)))
      (le_of_not_gt (fun hl ↦ hb (.inr ⟨h.symm,hl⟩))))
  · exact Or.inl ⟨h, fun a ↦ ha (.inl a), fun a ↦ hb (.inl a)⟩

end Law
end DirectedTriangle
