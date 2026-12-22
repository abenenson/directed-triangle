module
public import DirectedTriangle.Graph
public import Mathlib.Logic.Equiv.Fin.Basic
public import Lean.Elab.Term
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! # Prefix-extension coverage

A row has one witness per ternary column. The verifier accepts either
a triangle through the new vertex or a permutation to a listed child.
No property of the program choosing the witnesses is used.
-/

@[expose] public section
namespace DirectedTriangle.Census

/-- Read a page of hexadecimal data as a literal. All data is untrusted. -/
scoped elab "hexPage " s:str : term => do
  let mut x := 0
  for c in s.getString.toList do
    if c.isWhitespace then continue
    if c.isDigit then
      x := x * 16 + (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then
      x := x * 16 + (c.toNat - 'a'.toNat) + 10
    else
      throwError "malformed page"
  return Lean.mkNatLit x

/-- Extract a 32-bit unsigned entry. -/
def readWord (page i : ℕ) := (page >>> (32 * i)) % 4294967296

/-- Bounded conjunction with a half-open upper endpoint. -/
def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · exact ih h.2 i hl
    · exact h.1

/-- Pair bits run in order of increasing larger endpoint. -/
def edge (w i j : ℕ) : Bool :=
  if i < j then ((w >>> (j * (j - 1) + 2 * i)) % 2 == 1)
  else if j < i then ((w >>> (i * (i - 1) + 2 * j + 1)) % 2 == 1)
  else false

/-- Incidence with the final vertex. -/
def trit (z i : ℕ) := z / 3 ^ i % 3

/-- The graph obtained by adjoining one column. -/
def extend (n w z i j : ℕ) : Bool :=
  if i = n then j != n && trit z j == 2
  else if j = n then trit z i == 1
  else edge w i j

/-- Array of graph words, with unconstrained reads outside the used range. -/
structure Table where
  size : ℕ
  get : ℕ → ℕ

/-- The permutation proposed by a packed witness. -/
def dest (c i : ℕ) := (c >>> (13 + 3 * i)) % 8

/-- Check one proposed child or one proposed directed triangle. -/
def test (t : Table) (n w z c : ℕ) : Bool :=
  if c ≥ 2 ^ 31 then
    let i := (c / 8) % 8
    let j := c % 8
    i < n && j < n && edge w i j && trit z i == 2 && trit z j == 1
  else
    let k := c % 8192
    k < t.size && every (fun i ↦
      dest c i ≤ n && every (fun j ↦
        (i == j || dest c i != dest c j) &&
        (edge (t.get k) i j == extend n w z (dest c i) (dest c j))) (n + 1)) (n + 1)

/-- Supply the whole row, including forbidden columns. -/
def row (t : Table) (n w : ℕ) (cert : ℕ → ℕ) :=
  every (fun z ↦ test t n w z (cert z)) (3 ^ n)

variable {V : Type} {n : ℕ} (G : Graph V)

/-- Every tuple of draws induces a listed word after a permutation. -/
def Covers (t : Table) (n : ℕ) : Prop :=
  ∀ v : Fin n → V, ∃ (k : ℕ) (_ : k < t.size) (σ : Equiv.Perm (Fin n)),
    ∀ i j : Fin n, edge (t.get k) i j = true ↔ G.arc (v (σ i)) (v (σ j))

/-- Every finite ternary column has an index. -/
theorem column (a : ℕ → ℕ) (ha : ∀ i, a i < 3) (n : ℕ) :
    ∃ z < 3 ^ n, ∀ i < n, trit z i = a i := by
  induction n generalizing a with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, h⟩ := ih (fun i ↦ a (i + 1)) (fun i ↦ ha _)
    have h0 := ha 0
    refine ⟨a 0 + 3 * z, by rw [pow_succ]; omega, ?_⟩
    rintro (_ | i) hi
    · simp [trit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · have he : (a 0 + 3 * z) / 3 = z := by omega
      rw [trit, pow_succ', ← Nat.div_div_eq_div_mul, he]
      exact h i (by omega)

open scoped Classical in
theorem extension (v : Fin (n + 1) → V) (w : ℕ)
    (hw : ∀ i j : Fin n, edge w i j = true ↔ G.arc (v i.castSucc) (v j.castSucc)) :
    ∃ z < 3 ^ n, ∀ i j : Fin (n + 1),
      extend n w z i j = true ↔ G.arc (v i) (v j) := by
  let y := v (Fin.last n)
  let a (i : ℕ) := if h : i < n then
    if G.arc (v (Fin.castSucc ⟨i,h⟩)) y then 1
    else if G.arc y (v (Fin.castSucc ⟨i,h⟩)) then 2 else 0
    else 0
  obtain ⟨z, hz, h⟩ := column a (by intro i; unfold a; split_ifs <;> decide) n
  refine ⟨z, hz, ?_⟩
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [extend, G.loopless]
  · rename_i j
    have hc : trit z j = (if G.arc (v j.castSucc) y then 1
        else if G.arc y (v j.castSucc) then 2 else 0) := by
      rw [h j j.isLt, show a j = _ from dite_eq_left j.isLt]
    by_cases hj : G.arc (v j.castSucc) y
    · simp only [extend, Fin.val_last, Fin.val_castSucc, hc, ite_eq_left hj]
      simp [show ¬ G.arc (v (Fin.last n)) (v j.castSucc) from G.asymm hj]
    · simp only [extend, Fin.val_last, Fin.val_castSucc, hc, ite_eq_right hj]
      simp [j.isLt.ne, y]
  · rename_i i
    have hc : trit z i = (if G.arc (v i.castSucc) y then 1
        else if G.arc y (v i.castSucc) then 2 else 0) := by
      rw [h i i.isLt, show a i = _ from dite_eq_left i.isLt]
    simp only [extend, Fin.val_last, Fin.val_castSucc, hc, ite_eq_right i.isLt.ne]
    split_ifs <;> simp_all [y]
  · rename_i i j
    simpa [extend, i.isLt.ne, j.isLt.ne] using hw i j

theorem test_sound {t : Table} {w z c : ℕ} (hc : test t n w z c = true)
    (v : Fin (n + 1) → V) (he : ∀ i j : Fin (n + 1),
      extend n w z i j = true ↔ G.arc (v i) (v j)) :
    ∃ (k : ℕ) (_ : k < t.size) (σ : Equiv.Perm (Fin (n + 1))),
      ∀ i j : Fin (n + 1), edge (t.get k) i j = true ↔ G.arc (v (σ i)) (v (σ j)) := by
  unfold test at hc
  split at hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨hi, hj⟩, ha⟩, hb⟩, hd⟩ := hc
    let i : Fin (n + 1) := ⟨c / 8 % 8, by omega⟩
    let j : Fin (n + 1) := ⟨c % 8, by omega⟩
    have a := (he i j).mp (by simp [extend, i, j, hi.ne, hj.ne, ha])
    have b := (he j (Fin.last n)).mp (by simp [extend, j, hj.ne, hd])
    have d := (he (Fin.last n) i).mp (by simp [extend, i, hi.ne, hb])
    exact (G.triangle a b d).elim
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hh (i : Fin (n + 1)) := Bool.and_eq_true_iff.mp (every_spec hc.2 i i.isLt)
    let f : Fin (n + 1) → Fin (n + 1) :=
      fun i ↦ ⟨dest c i, Nat.lt_succ_of_le (of_decide_eq_true (hh i).1)⟩
    have hp (i j : Fin (n + 1)) :=
      Bool.and_eq_true_iff.mp (every_spec (hh i).2 j j.isLt)
    have inj : Function.Injective f := by
      intro i j hij
      have eq : dest c i = dest c j := congrArg Fin.val hij
      have hh' := (hp i j).1
      simp [eq] at hh'
      exact Fin.ext hh'
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    refine ⟨_, hc.1, σ, fun i j ↦ ?_⟩
    rw [beq_iff_eq.mp (hp i j).2]
    exact he (f i) (f j)

/-- Lift coverage through complete extension rows. -/
theorem step {s t : Table} (hs : Covers G s n) (cert : ℕ → ℕ → ℕ)
    (check : ∀ i < s.size, row t n (s.get i) (cert i) = true) :
    Covers G t (n + 1) := by
  intro v
  obtain ⟨i, hi, σ, hw⟩ := hs (fun j ↦ v j.castSucc)
  let τ : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquiv' (Fin.last n)).trans
      ((Equiv.optionCongr σ).trans (finSuccEquiv' (Fin.last n)).symm)
  have ht (j : Fin n) : τ j.castSucc = (σ j).castSucc := by
    simp [τ, finSuccEquiv'_below, Fin.castSucc_lt_last]
  obtain ⟨z, hz, he⟩ := extension G (v ∘ τ) (s.get i)
    (by intro j k; simpa [ht] using hw j k)
  obtain ⟨k, hk, ρ, hr⟩ := test_sound G (every_spec (check i hi) z hz) (v ∘ τ) he
  exact ⟨k, hk, ρ.trans τ, hr⟩

/-- The unique one-vertex pattern. -/
def start : Table := ⟨1, fun _ ↦ 0⟩

theorem base : Covers G start 1 := by
  intro v
  refine ⟨0, by decide, Equiv.refl _, ?_⟩
  intro i j
  have h := Subsingleton.elim i j
  subst j
  simp [edge, G.loopless]

end DirectedTriangle.Census
