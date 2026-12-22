module
public import DirectedTriangle.Word
public import DirectedTriangle.Critical

/-! # Uniform interface for the score rules

Degree parameters use denominator 10¹² and the multiplier α in
k² ≤ αh uses 10⁵. One common multiplier clears all local denominators.
-/

@[expose] public section
namespace DirectedTriangle
open Census

def scale : ℕ := 441 * 10^18

structure Stage where
  degree : ℕ
  prior : ℕ
  alpha : ℕ
  regular : Bool

namespace Stage
variable (c : Stage)

noncomputable def t : ℝ := c.degree / 10^12
noncomputable def b : ℝ := c.prior / 10^12
noncomputable def α : ℝ := c.alpha / 10^5

theorem alpha_nonneg : 0 ≤ c.α := by unfold α; positivity

variable {V : Type} [Fintype V]

/-- Hypotheses shared between a regular final graph and an auxiliary
graph with a degree floor. Only the former can use signed degrees. -/
structure Context (G : Graph V) (p : Law V) : Prop where
  floor : ∀ i, c.t ≤ p.mass (G.arc i)
  exact_degree : c.regular = true → ∀ i, p.mass (G.arc i) = c.t
  linear : ∀ (I : Type) (F : Upset I) (v : I → V), F.Witness v G →
    c.t ≤ p.mass (F.outside v G) + c.b * p.mass (F.inside v G)
  proper : ∀ (I : Type) (F : Upset I) (v : I → V) (i : I),
    (∀ A, F.hit A → i ∈ A) → p.Bounds G (F.inside v G) c.b c.α

theorem of_regular {G : Graph V} {p : Law V} (h : Regular G p c.t c.α)
    (e : c.b = c.t) : c.Context G p where
  floor i := (h.degree i).ge
  exact_degree _ := h.degree
  linear I F v hw := by rw [e]; exact h.linear I F v hw
  proper I F v i hi := by rw [e]; exact h.proper I F v i hi

end Stage

/-- A row program contributes to a score on six draws. -/
structure Part where
  vec : ℕ → Vec
  test : ℕ → Bool
  score : ∀ {V : Type}, Graph V → Score V

namespace Part
variable {V : Type} {G : Graph V} {c : Stage} {s r : Part}

/-- The input to a local check is the exact five-position word. -/
def Accepted (s : Part) (G : Graph V) : Prop :=
  ∀ a b c d x : V, s.test (G.five a b c d x) = true ∧
    Matches G (tuple5 a b c d x) (edge (G.five a b c d x))

/-- Integer and semantic interpretations agree on every accepted row. -/
def Correct (s : Part) : Prop :=
  ∀ {V : Type} (G : Graph V) (v : Fin 5 → V) (w : ℕ), Matches G v (edge w) →
    s.test w = true → ∀ y z, z < 243 → Column G v y z →
    (s.vec w).Eval z (s.score G (v 0) (v 1) (v 2) (v 3) (v 4) y)

def Positive (s : Part) (c : Stage) : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (p : Law V), c.Context G p →
    s.Accepted G → 0 ≤ (s.score G).mean p

def add (s r : Part) : Part where
  vec w := (s.vec w).add (r.vec w)
  test w := s.test w && r.test w
  score G a b c d x y := s.score G a b c d x y + r.score G a b c d x y

theorem Correct.add (h : s.Correct) (g : r.Correct) : (s.add r).Correct := by
  intro V G v w hv ht y z hz hy
  have e := Bool.and_eq_true_iff.mp ht
  exact (h G v w hv e.1 y z hz hy).add (g G v w hv e.2 y z hz hy) hz

theorem Accepted.left (h : (s.add r).Accepted G) : s.Accepted G :=
  fun a b c d x ↦ ⟨(Bool.and_eq_true_iff.mp (h a b c d x).1).1, (h a b c d x).2⟩

theorem Accepted.right (h : (s.add r).Accepted G) : r.Accepted G :=
  fun a b c d x ↦ ⟨(Bool.and_eq_true_iff.mp (h a b c d x).1).2, (h a b c d x).2⟩

theorem mean_add [Fintype V] (p : Law V) :
    ((s.add r).score G).mean p = (s.score G).mean p + (r.score G).mean p := by
  unfold Score.mean add
  simp only [Law.avg_add]

theorem Positive.add (h : s.Positive c) (g : r.Positive c) : (s.add r).Positive c := by
  intro V fv G p hc ht
  rw [mean_add]
  exact add_nonneg (h G p hc ht.left) (g G p hc ht.right)

def rows (s : Part) : Rows where
  value w := (s.vec (root5 w)).offset
  check w := s.test (root5 w) && (s.vec (root5 w)).safe

theorem Correct.sound (h : s.Correct) (G : Graph V) : s.rows.Sound G (s.score G).tuple := by
  intro w hw v hv y z hz hy
  have he := Bool.and_eq_true_iff.mp hw
  rw [Score.snoc]
  exact ((h G v _ hv.norm he.1 y z hz hy).offset_eq hz he.2).symm.le

theorem checked {b : ℕ → ℕ → ℕ} (G : Graph V)
    (test : ∀ k < level5.size, s.rows.upperCheck b k = true) : s.Accepted G :=
  Rows.all_five test (good := fun w ↦ s.test w = true)
    (fun _ h ↦ (Bool.and_eq_true_iff.mp h).1) G

theorem score_bound [Fintype V] {b : ℕ → ℕ → ℕ} (p : Law V)
    (hc : c.Context G p) (h : s.Correct) (hp : s.Positive c)
    (test : ∀ k < level5.size, s.rows.upperCheck b k = true) :
    ∃ f : (Fin 6 → V) → ℝ, 0 ≤ (p.iid (Fin 6)).avg f ∧ Majorizes G f (2^190) b :=
  ⟨(s.score G).tuple, by rw [Score.mean_eq]; exact hp G p hc (checked G test),
    Rows.majorize (h.sound G) test⟩

end Part

namespace Squares
variable {s : Squares}

noncomputable def part (s : Squares) : Part where
  vec w := Vec.scale scale (s.vec w)
  test _ := true
  score G a b c d x y := scale * s.score G a b c d x y

theorem Valid.correct (hs : s.Valid) : s.part.Correct := by
  intro V G v w hv _ y z hz hy
  exact (hs.eval (reading hv hy) hz).scale scale hz

theorem Valid.positive (hs : s.Valid) (c : Stage) : s.part.Positive c := by
  intro V fv G p _ _
  unfold part Score.mean
  simp only [Law.avg_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (hs.mean G p)

end Squares
end DirectedTriangle
