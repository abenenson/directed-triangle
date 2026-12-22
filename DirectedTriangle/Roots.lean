module
public import DirectedTriangle.Singles

/-! # Restricting a prefix to the active roots -/

@[expose] public section
namespace DirectedTriangle
open Census

variable {V : Type} {G : Graph V} {v : Fin 5 → V} {w z n : ℕ} {y : V}

def takeRoots (hn : n ≤ 5) (v : Fin 5 → V) : Fin n → V := fun i ↦ v (Fin.castLE hn i)

def oneRoot (a : V) : Fin 1 → V := fun _ ↦ a
def twoRoots (a b : V) : Fin 2 → V := fun i ↦ if i = 0 then a else b
def threeRoots (a b c : V) : Fin 3 → V := fun i ↦ if i = 0 then a else if i = 1 then b else c
def fourRoots (a b c d : V) : Fin 4 → V :=
  fun i ↦ if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem take_one (v : Fin 5 → V) : takeRoots (n := 1) (by decide) v = oneRoot (v 0) := by
  funext i
  have h : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

theorem take_two (v : Fin 5 → V) : takeRoots (n := 2) (by decide) v = twoRoots (v 0) (v 1) := by
  funext i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem take_three (v : Fin 5 → V) :
    takeRoots (n := 3) (by decide) v = threeRoots (v 0) (v 1) (v 2) := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

theorem take_four (v : Fin 5 → V) :
    takeRoots (n := 4) (by decide) v = fourRoots (v 0) (v 1) (v 2) (v 3) := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem Census.Matches.take (h : Matches G v (edge w)) (hn : n ≤ 5) :
    Matches G (takeRoots hn v) (edge w) :=
  fun i j ↦ h (Fin.castLE hn i) (Fin.castLE hn j)

theorem Census.Column.take (h : Column G v y z) (hn : n ≤ 5) :
    Family.Sees G (takeRoots hn v) y z := fun i ↦ h (Fin.castLE hn i)

theorem Census.Matches.three (h : Matches G v (edge w)) :
    root3 w = G.three (v 0) (v 1) (v 2) := by
  have e0 : field w 0 = G.digit (v 0) (v 1) := h.entry 0 1 (by decide)
  have e1 : field w 1 = G.digit (v 0) (v 2) := h.entry 0 2 (by decide)
  have e2 : field w 2 = G.digit (v 1) (v 2) := h.entry 1 2 (by decide)
  rw [root3_eq, e0, e1, e2]
  rfl

theorem Census.Matches.four (h : Matches G v (edge w)) :
    root4 w = Squares.fourIndex G (v 0) (v 1) (v 2) (v 3) := by
  rw [root4_eq]
  have e0 : field w 0 = G.digit (v 0) (v 1) := h.entry 0 1 (by decide)
  have e1 : field w 1 = G.digit (v 0) (v 2) := h.entry 0 2 (by decide)
  have e2 : field w 2 = G.digit (v 1) (v 2) := h.entry 1 2 (by decide)
  have e3 : field w 3 = G.digit (v 0) (v 3) := h.entry 0 3 (by decide)
  have e4 : field w 4 = G.digit (v 1) (v 3) := h.entry 1 3 (by decide)
  have e5 : field w 5 = G.digit (v 2) (v 3) := h.entry 2 3 (by decide)
  rw [e0, e1, e2, e3, e4, e5]
  rfl

theorem Census.Matches.left (h : Matches G v (edge w)) :
    left4 w = Squares.singleIndex G (v 0) (v 1) (v 2) (v 3) (v 4) := by
  have e0 : field w 6 = G.digit (v 0) (v 4) := h.entry 0 4 (by decide)
  have e1 : field w 7 = G.digit (v 1) (v 4) := h.entry 1 4 (by decide)
  have e2 : field w 8 = G.digit (v 2) (v 4) := h.entry 2 4 (by decide)
  have e3 : field w 9 = G.digit (v 3) (v 4) := h.entry 3 4 (by decide)
  rw [left4, e0, e1, e2, e3]
  rfl

theorem Census.Matches.self_column (h : Matches G v (edge w)) :
    Family.Sees G (fourRoots (v 0) (v 1) (v 2) (v 3)) (v 4) (left4 w) := by
  rw [h.left]
  have ha := G.digit_lt (v 0) (v 4)
  have hb := G.digit_lt (v 1) (v 4)
  have hc := G.digit_lt (v 2) (v 4)
  have hd := G.digit_lt (v 3) (v 4)
  intro i
  have e : trit (Squares.singleIndex G (v 0) (v 1) (v 2) (v 3) (v 4)) i =
      G.digit (fourRoots (v 0) (v 1) (v 2) (v 3) i) (v 4) := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;>
      norm_num [fourRoots, trit, Squares.singleIndex, col4] <;> omega
  rw [e]
  generalize fourRoots _ _ _ _ i = x
  unfold Graph.digit
  by_cases h : G.arc x (v 4)
  · simp [h, G.asymm h]
  · by_cases a : G.arc (v 4) x <;> simp [h, a]

namespace Law
variable [Fintype V] (p : Law V) {I : Type} {l : List I}

theorem avg2_list {f : I → V → V → ℝ}
    (h : ∀ i ∈ l, 0 ≤ p.avg fun x ↦ p.avg (f i x)) :
    0 ≤ p.avg fun x ↦ p.avg fun y ↦ (l.map fun i ↦ f i x y).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, avg_add]
    exact add_nonneg (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi]))

theorem avg3_list {f : I → V → V → V → ℝ}
    (h : ∀ i ∈ l, 0 ≤ p.avg fun x ↦ p.avg fun y ↦ p.avg (f i x y)) :
    0 ≤ p.avg fun x ↦ p.avg fun y ↦ p.avg fun z ↦ (l.map fun i ↦ f i x y z).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, avg_add]
    exact add_nonneg (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi]))

theorem avg4_list {f : I → V → V → V → V → ℝ}
    (h : ∀ i ∈ l, 0 ≤ p.avg fun a ↦ p.avg fun b ↦ p.avg fun x ↦ p.avg (f i a b x)) :
    0 ≤ p.avg fun a ↦ p.avg fun b ↦ p.avg fun x ↦ p.avg fun y ↦
      (l.map fun i ↦ f i a b x y).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, avg_add]
    exact add_nonneg (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi]))

end Law
end DirectedTriangle
