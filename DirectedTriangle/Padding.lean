module
public import DirectedTriangle.Initial
public import DirectedTriangle.Stage

/-! # Adding a source before the density test

The bounds here apply to every supported weight vector. An initial
source does not change the ordered missing mass. Every selected old
vertex still sees exactly its original internal degree.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace DirectedTriangle

variable {V : Type} [Fintype V] {G : Graph V} {b α : ℝ}

structure Controls (G : Graph V) (b α : ℝ) : Prop where
  degree : ∀ s w k, Supported s w → (∀ i ∈ s, k ≤ out G w i) → k ≤ b * ∑ i, w i
  hole : ∀ s w k, Supported s w → (∀ i ∈ s, k ≤ out G w i) →
    0 < k → k^2 ≤ α * missing G w

theorem Prior.controls {m : ℕ} (h : Prior V m b α) (hs : Fintype.card V < m)
    {d : ℝ} (hd : b ≤ d) (G : Graph V) : Controls G d α where
  degree _ _ _ hw hf :=
    (h.degree _ _ _ _ ((Finset.card_le_univ _).trans_lt hs) hw hf).trans
      (mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun i _ ↦ hw.nonneg i))
  hole s w k hw hf := h.hole G s w k ((Finset.card_le_univ _).trans_lt hs) hw hf

namespace Graph
variable (G)

def pad : Graph (Option V) where
  arc
    | none, some _ => True
    | some i, some j => G.arc i j
    | _, _ => False
  asymm := by
    intro i j h
    cases i <;> cases j <;> simp_all [G.asymm]
  triangle := by
    intro i j k h a
    cases i <;> cases j <;> cases k <;> first | exact G.triangle h a | simp_all

theorem pad_missing (x : Option V → ℝ) :
    missing G.pad x = missing G (fun i ↦ x (some i)) := by
  unfold missing
  simp [Fintype.sum_option, pad, ind]

theorem pad_some (x : Option V → ℝ) (i : V) :
    out G.pad x (some i) = out G (fun j ↦ x (some j)) i := by
  simp [out, Fintype.sum_option, pad, ind]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : G.arc i j <;> simp [h]

theorem pad_none (x : Option V → ℝ) :
    out G.pad x none = ∑ i, x (some i) := by
  simp [out, Fintype.sum_option, pad, ind]

end Graph

namespace Controls
variable {s : Finset (Option V)} {w : Option V → ℝ} {k : ℝ}

theorem old (hw : Supported s w) (hf : ∀ i ∈ s, k ≤ out G.pad w i) (hk : 0 < k) :
    ∃ r : Finset V, Supported r (fun i ↦ w (some i)) ∧
      ∀ i ∈ r, k ≤ out G (fun j ↦ w (some j)) i := by
  let r := Finset.univ.filter fun i ↦ some i ∈ s
  have hr (i : V) : i ∈ r ↔ some i ∈ s := by simp [r]
  have he : r.Nonempty := by
    obtain ⟨a, ha⟩ := hw.inhabited
    cases a with
    | some a => exact ⟨a, (hr a).mpr ha⟩
    | none =>
      have h := hf _ ha
      rw [Graph.pad_none] at h
      by_contra hn
      have eq (i : V) : w (some i) = 0 :=
        hw.vanishes _ (fun hi ↦ hn ⟨i, (hr i).mpr hi⟩)
      simp only [eq, Finset.sum_const_zero] at h
      exact (not_le_of_gt hk) h
  refine ⟨r, ⟨he, fun i ↦ hw.nonneg _, fun i hi ↦ hw.vanishes _ (mt (hr i).mpr hi)⟩, ?_⟩
  intro i hi
  rw [← G.pad_some]
  exact hf _ ((hr i).mp hi)

theorem pad (h : Controls G b α) (hb : 0 ≤ b) : Controls G.pad b α where
  degree s w k hw hf := by
    by_cases hk : 0 < k
    · obtain ⟨r,hr,hl⟩ := old hw hf hk
      apply (h.degree _ _ _ hr hl).trans
      rw [Fintype.sum_option]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hw.nonneg _)) hb
    · exact (le_of_not_gt hk).trans
        (mul_nonneg hb (Finset.sum_nonneg fun i _ ↦ hw.nonneg i))
  hole s w k hw hf hk := by
    obtain ⟨r,hr,hl⟩ := old hw hf hk
    rw [G.pad_missing]
    exact h.hole _ _ _ hr hl hk

end Controls

/-- Old masses are multiplied by t. Place the unused mass at the source. -/
def paddedLaw {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t)
    (hm : t * (∑ i, x i) ≤ 1) : Law (Option V) where
  weight
    | none => 1 - t * ∑ i, x i
    | some i => t * x i
  nonneg := by
    rintro (_ | i)
    · exact sub_nonneg.mpr hm
    · exact mul_nonneg ht.le (hx i)
  total := by rw [Fintype.sum_option]; simp [← Finset.mul_sum]

variable {x : V → ℝ} {t : ℝ}

theorem UnitFloor.pad_floor [Nonempty V] (h : UnitFloor G x) (ht : 0 < t)
    (hm : t * (∑ i, x i) ≤ 1) (i : Option V) :
    t ≤ (paddedLaw h.nonneg ht hm).mass (G.pad.arc i) := by
  change t ≤ out G.pad (paddedLaw h.nonneg ht hm).weight i
  cases i with
  | none =>
    rw [G.pad_none]
    change t ≤ ∑ i, t * x i
    rw [← Finset.mul_sum]
    obtain ⟨j⟩ := ‹Nonempty V›
    exact le_mul_of_one_le_right ht.le ((h.floor j).trans (Finset.sum_le_sum fun k _ ↦ by
      by_cases he : G.arc j k <;> simp [ind, he, h.nonneg k]))
  | some i =>
    rw [G.pad_some]
    change t ≤ ∑ j, t * x j * ind (G.arc i j)
    simp only [mul_assoc, ← Finset.mul_sum]
    exact le_mul_of_one_le_right ht.le (h.floor i)

theorem padded_missing (G : Graph V) (hx : ∀ i, 0 ≤ x i) (ht : 0 < t)
    (hm : t * (∑ i, x i) ≤ 1) :
    missing G.pad (paddedLaw hx ht hm).weight = t^2 * missing G x := by
  rw [G.pad_missing]
  change missing G (fun i ↦ t*x i) = _
  simp only [missing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ ↦ by ring)

end DirectedTriangle
