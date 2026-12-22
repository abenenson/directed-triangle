module
public import DirectedTriangle.Orders
public import DirectedTriangle.Deletion

/-! # Evaluating incidence in any order -/

@[expose] public section
namespace DirectedTriangle.Census

/-- Directed edge address for unequal endpoints. -/
def addr (i j : ℕ) := if i < j then j * (j - 1) + 2 * i else i * (i - 1) + 2 * j + 1

def src (k : ℕ) := (640221459941233672 >>> (3*k)) % 8
def dst (k : ℕ) := (510085729822220417 >>> (3*k)) % 8

theorem ends {i j : ℕ} (hi : i < 5) (hj : j < 5) (hne : i ≠ j) :
    addr i j < 20 ∧ src (addr i j) = i ∧ dst (addr i j) = j := by
  have h : every (fun i ↦ every (fun j ↦ i == j ||
      (addr i j < 20 && src (addr i j) == i && dst (addr i j) == j)) 5) 5 = true :=
    by decide +kernel
  have hc := every_spec (every_spec h i hi) j hj
  simpa [hne, and_assoc] using hc

/-- Little-endian digits in base b. -/
def pack (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f 0 + b * pack b (fun i ↦ f (i+1)) n

theorem unpack {b i n : ℕ} {f : ℕ → ℕ} (hi : i < n) (h : ∀ j, f j < b) :
    pack b f n / b^i % b = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hb : 0 < b := Nat.zero_lt_of_lt (h 0)
      rw [pack, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (h 0), zero_add]
      exact ih (by omega) (fun j ↦ h (j+1))

def relabel (w t : ℕ) : ℕ :=
  pack 2 (fun k ↦ (edge w (pos t (src k)) (pos t (dst k))).toNat) 20

theorem relabel_spec {w t i j : ℕ} (hi : i < 5) (hj : j < 5) :
    edge (relabel w t) i j = edge w (pos t i) (pos t j) := by
  by_cases he : i = j
  · subst j
    simp [edge]
  obtain ⟨hk, hs, hd⟩ := ends hi hj he
  have e : edge (relabel w t) i j =
      ((relabel w t >>> addr i j) % 2 == 1) := by
    unfold edge addr
    split
    · rfl
    · rw [ite_eq_left (by omega)]
  rw [e, Nat.shiftRight_eq_div_pow, relabel, unpack hk (by
    intro k
    cases edge w (pos t (src k)) (pos t (dst k)) <;> decide), hs, hd]
  cases edge w (pos t i) (pos t j) <;> decide

variable {V : Type} {G : Graph V} {v : Fin 5 → V} {w z : ℕ}

theorem prefix_perm (t : Fin 120) (h : Matches G v (edge w)) :
    Matches G (v ∘ order t) (edge (relabel w t)) := by
  intro i j
  rw [relabel_spec i.isLt j.isLt]
  exact h (order t i) (order t j)

/-- Incidence on a final independent draw. -/
def Column (G : Graph V) (v : Fin 5 → V) (y : V) (z : ℕ) : Prop :=
  ∀ i : Fin 5, (trit z i = 1 ↔ G.arc (v i) y) ∧ (trit z i = 2 ↔ G.arc y (v i))

theorem column_prev {t : ℕ} {y : V} (ht : t < 119) (hz : z < 243)
    (h : Column G (v ∘ order ⟨t+1, by omega⟩) y z) :
    Column G (v ∘ order ⟨t, by omega⟩) y (nextCol (changeAt (t+1)) z) := by
  have hq : changeAt (t+1) < 4 := Nat.mod_lt _ (by decide)
  intro i
  have hi : nextPos (changeAt (t+1)) i < 5 := by
    have := i.isLt
    unfold nextPos
    split_ifs <;> omega
  let j : Fin 5 := ⟨_, hi⟩
  have e : order ⟨t, by omega⟩ i = order ⟨t+1, by omega⟩ j :=
    Fin.ext ((pos_spec (by omega : t < 120) i.isLt).2.2 ht)
  rw [(slide_all hq hz).incidence i i.isLt, Function.comp_apply, e]
  exact h j

end DirectedTriangle.Census
