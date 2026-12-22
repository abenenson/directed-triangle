module
public import DirectedTriangle.Orbit
public import DirectedTriangle.Census

/-! # Certified deletion maps

For each position the supplied map must put that position last, preserve
the entire directed relation and exhibit a listed prefix. The check does
not depend on the numerical score.
-/

@[expose] public section
namespace DirectedTriangle.Census

/-- A deletion map references one of at most 512 prefixes. -/
def parent (a : ℕ) := a % 512

/-- Ternary column on the deleted position. -/
def columnId (a : ℕ) := (a >>> 9) % 256

/-- Reorder the vertices to put the chosen position last. -/
def place (a i : ℕ) := (a >>> (17 + 3 * i)) % 8

/-- Validate the map and the graph induced in that order. -/
def peel (s : Table) (n w l a : ℕ) : Bool :=
  parent a < s.size && columnId a < 3 ^ n && place a n == l &&
    every (fun i ↦ place a i ≤ n && every (fun j ↦
      (i == j || place a i != place a j) &&
      (extend n (s.get (parent a)) (columnId a) i j == edge w (place a i) (place a j)))
        (n + 1)) (n + 1)

variable {V : Type} {n : ℕ} {s t : Table} {w a : ℕ} {G : Graph V}

/-- Exact incidence on all ordered pairs, including the diagonal. -/
def Matches (G : Graph V) (v : Fin n → V) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ i j : Fin n, f i j = true ↔ G.arc (v i) (v j)

theorem peel_sound {l : Fin (n + 1)} {v : Fin (n + 1) → V} (h : Matches G v (edge w))
    (hc : peel s n w l a = true) :
    parent a < s.size ∧ columnId a < 3 ^ n ∧
    ∃ σ : Equiv.Perm (Fin (n + 1)), σ (Fin.last n) = l ∧
      (∀ i, (σ i).val = place a i) ∧
      Matches G (v ∘ σ) (extend n (s.get (parent a)) (columnId a)) := by
  simp only [peel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨ha, hb⟩, hl⟩, hp⟩ := hc
  have hh (i : Fin (n + 1)) := Bool.and_eq_true_iff.mp (every_spec hp i i.isLt)
  let f : Fin (n + 1) → Fin (n + 1) :=
    fun i ↦ ⟨place a i, Nat.lt_succ_of_le (of_decide_eq_true (hh i).1)⟩
  have eq (i j : Fin (n + 1)) :=
    Bool.and_eq_true_iff.mp (every_spec (hh i).2 j j.isLt)
  have inj : Function.Injective f := by
    intro i j hij
    have he : place a i = place a j := congrArg Fin.val hij
    have h' := (eq i j).1
    simp [he] at h'
    exact Fin.ext h'
  let σ := Equiv.ofBijective f inj.bijective_of_finite
  refine ⟨ha, hb, σ, Fin.ext hl, fun _ ↦ rfl, fun i j ↦ ?_⟩
  rw [beq_iff_eq.mp (eq i j).2]
  exact h (f i) (f j)

/-- A reusable bank of maps, one per representative and possible final draw. -/
def Maps (s t : Table) (n : ℕ) (a : ℕ → ℕ → ℕ) : Prop :=
  ∀ k < t.size, ∀ j < n + 1, peel s n (t.get k) j (a k j) = true

/-- A sum of unsigned entries. -/
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => total f m + f m

theorem total_cast (f : ℕ → ℕ) (m : ℕ) :
    (total f m : ℝ) = ∑ i : Fin m, (f i : ℝ) := by
  induction m with
  | zero => simp [total]
  | succ m ih => simp [total, ih, Fin.sum_univ_castSucc]

/-- A table majorizes the full sum on the first five slots. -/
def Majorizes (G : Graph V) (f : (Fin 6 → V) → ℝ) (bias : ℕ)
    (b : ℕ → ℕ → ℕ) : Prop :=
  ∀ k < level5.size, ∀ z < 243, ∀ v : Fin 6 → V,
    Matches G v (extend 5 (level5.get k) z) →
    Law.orbit (fun u : Fin 5 → V ↦ f (Fin.snoc u (v (Fin.last 5))))
      (fun j ↦ v j.castSucc) ≤ (b k z : ℝ) - bias

/-- Terminal test on a single representative. -/
def terminal (a b : ℕ → ℕ → ℕ) (bias k : ℕ) :=
  Nat.blt (total (fun j ↦ b (parent (a k j)) (columnId (a k j))) 6) (6 * bias)

theorem terminal_sound {a b : ℕ → ℕ → ℕ} {bias k : ℕ} {f : (Fin 6 → V) → ℝ}
    (maps : Maps level5 level6 5 a) (hb : Majorizes G f bias b)
    (hk : k < level6.size) (ok : terminal a b bias k = true)
    {v : Fin 6 → V} (hv : Matches G v (edge (level6.get k))) : Law.orbit f v < 0 := by
  have H (i : Fin 6) := peel_sound (n := 5) (l := i) hv (maps k hk i i.isLt)
  choose σ he using fun i ↦ (H i).2.2
  rw [Law.orbit_last f v σ (fun i ↦ (he i).1)]
  refine lt_of_le_of_lt (Finset.sum_le_sum
    (g := fun i : Fin 6 ↦ (b (parent (a k i)) (columnId (a k i)) : ℝ) - bias) (fun i _ ↦ ?_)) ?_
  · have le := hb _ (H i).1 _ (H i).2.1 _ (he i).2.2
    simp only [Function.comp_apply, (he i).1] at le
    exact le
  · have hlt : total (fun j ↦ b (parent (a k j)) (columnId (a k j))) 6 < 6 * bias :=
      Nat.blt_eq.mp ok
    have ht := Nat.cast_lt (α := ℝ) |>.mpr hlt
    rw [total_cast] at ht
    rw [Finset.sum_sub_distrib, sub_neg]
    simpa using ht

end DirectedTriangle.Census
