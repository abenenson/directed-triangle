module
public import DirectedTriangle.Coordinates

/-! # Monotone column events

Each bit mask denotes a predicate on all 243 last columns. Intersections
and unions are exact, including empty families.
-/

@[expose] public section
namespace DirectedTriangle
set_option Elab.async false
open Census
open scoped Classical

namespace Event

def full := 2^radix-1
def allBits := full * Lanes.ones radix 243

def At (a z : ℕ) (P : Prop) : Prop :=
  Lanes.get radix a z = if P then full else 0

def bit (a : ℕ) : Vec := ⟨a &&& Lanes.ones radix 243, 0, 1⟩

variable {a b i z : ℕ} {P Q : Prop}

theorem At.congr (h : At a z P) (e : P ↔ Q) : At a z Q := propext e ▸ h

theorem At.inter (h : At a z P) (g : At b z Q) : At (a &&& b) z (P ∧ Q) := by
  unfold At at *
  rw [Lanes.get_and, h, g]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem At.union (h : At a z P) (g : At b z Q) : At (a ||| b) z (P ∨ Q) := by
  unfold At at *
  rw [Lanes.get_or, h, g]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem empty (z : ℕ) : At 0 z False := by simp [At, Lanes.get]

theorem all (hz : z < 243) : At allBits z True := by
  unfold At allBits
  rw [Lanes.get_const (by decide) hz (by decide), ite_eq_left trivial]

theorem At.eval (h : At a z P) (hz : z < 243) : (bit a).Eval z (ind P) := by
  intro _
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ by simp [bit, Lanes.get], ?_⟩
  · rw [bit, Lanes.get_and, Lanes.get_ones (by decide) hj]
    exact Nat.and_le_right
  · unfold At at h
    rw [bit, Lanes.get_and, Lanes.get_ones (by decide) hz, h, Nat.and_one_is_mod]
    by_cases hp : P
    · rw [ite_eq_left hp, show full % 2 = 1 by decide]
      simp [Lanes.get, ind, hp]
    · simp [Lanes.get, ind, hp]

def stripeTest (i a z : ℕ) :=
  Gram.read (stripe i a) z == if trit z i == a then full else 0

set_option maxHeartbeats 6000000 in
theorem stripe_ok (hi : i < 5) (ha : a < 3) (hz : z < 243) :
    At (stripe i a) z (trit z i = a) := by
  have ht : every (fun j ↦ every (fun b ↦ every (stripeTest j b) 243) 3) 5 = true :=
    by decide +kernel
  have h := every_spec (every_spec (every_spec ht i hi) a ha) z hz
  simp only [stripeTest, Gram.read_eq, beq_iff_eq] at h
  unfold At
  by_cases he : trit z i = a <;> simpa [he, Gram.width, radix] using h

variable {I : Type}

def meet (f : I → ℕ) (s : List I) := s.foldr (fun i v ↦ f i &&& v) allBits
def join (f : I → ℕ) (s : List I) := s.foldr (fun i v ↦ f i ||| v) 0

theorem fold_spec {top : ℕ} (ha : At top z True) (s : List I) {f : I → ℕ} {U : I → Prop}
    (hf : ∀ i, At (f i) z (U i)) :
    At (s.foldr (fun i v ↦ f i &&& v) top) z (∀ i ∈ s, U i) := by
  induction s with
  | nil => exact ha.congr (by simp)
  | cons i s ih => exact ((hf i).inter ih).congr (by simp)

theorem meet_spec (hz : z < 243) (s : List I) {f : I → ℕ} {U : I → Prop}
    (hf : ∀ i, At (f i) z (U i)) :
    At (meet f s) z (∀ i ∈ s, U i) :=
  fold_spec (all hz) s hf

theorem join_spec (s : List I) {f : I → ℕ} {U : I → Prop}
    (hf : ∀ i, At (f i) z (U i)) :
    At (join f s) z (∃ i ∈ s, U i) := by
  induction s with
  | nil => exact (empty z).congr (by simp)
  | cons i s ih => exact ((hf i).union ih).congr (by simp)

end Event

/-- An upset presented by its generators. -/
abbrev Family (n : ℕ) := List (List (Fin n))

namespace Family
open Event
variable {n : ℕ} (F : Family n)

def upset : Upset (Fin n) where
  hit A := ∃ s ∈ F, ∀ i ∈ s, i ∈ A
  mono := by
    rintro A B sub ⟨s,hs,h⟩
    exact ⟨s, hs, fun i hi ↦ sub (h i hi)⟩

def applyBits (f : Fin n → ℕ) := join (meet f) F

def inside := F.applyBits (fun i ↦ stripe i 1)
def envelope := F.applyBits (fun i ↦ stripe i 0 ||| stripe i 1)
def outside := (bit F.envelope).sub (bit F.inside)

variable {V : Type} {G : Graph V} {v : Fin n → V} {y : V} {z : ℕ}

/-- Only the first n root positions are inspected. -/
def Sees (G : Graph V) (v : Fin n → V) (y : V) (z : ℕ) :=
  ∀ i : Fin n, (trit z i = 1 ↔ G.arc (v i) y) ∧ (trit z i = 2 ↔ G.arc y (v i))

theorem inside_at (hn : n ≤ 5) (hz : z < 243) (h : Sees G v y z) :
    At F.inside z (F.upset.inside v G y) :=
  join_spec F fun s ↦ meet_spec hz s fun i ↦
    (stripe_ok (i.isLt.trans_le hn) (by decide) hz).congr (h i).1

theorem envelope_at (hn : n ≤ 5) (hz : z < 243) (h : Sees G v y z) :
    At F.envelope z (F.upset.envelope v G y) := by
  apply join_spec F
  intro s
  apply meet_spec hz s
  intro i
  apply At.congr ((stripe_ok (i.isLt.trans_le hn) (by decide) hz).union
    (stripe_ok (i.isLt.trans_le hn) (by decide) hz))
  change trit z i = 0 ∨ trit z i = 1 ↔ ¬ G.arc y (v i)
  rw [← (h i).2]
  have he : trit z i < 3 := Nat.mod_lt _ (by decide)
  omega

theorem outside_eval (hn : n ≤ 5) (hz : z < 243) (h : Sees G v y z) :
    F.outside.Eval z (ind (F.upset.outside v G y)) := by
  have e : ind (F.upset.outside v G y) =
      ind (F.upset.envelope v G y) - ind (F.upset.inside v G y) := by
    by_cases a : F.upset.inside v G y
    · simp [Upset.outside, a, F.upset.inside_envelope v a, ind]
    · simp [Upset.outside, a, ind]
  rw [e]
  exact ((F.envelope_at hn hz h).eval hz).sub ((F.inside_at hn hz h).eval hz) hz

end Family
end DirectedTriangle
