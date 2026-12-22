module
public import DirectedTriangle.Project

/-! # Conditional averages on the six labelled positions -/

@[expose] public section
noncomputable section
namespace DirectedTriangle
open scoped Classical
variable {V : Type} [Fintype V]

/-- Scores in the order of the six independent draws. -/
abbrev Score (V : Type) := V → V → V → V → V → V → ℝ

def Score.tuple (f : Score V) (u : Fin 6 → V) := f (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)

def Score.mean (f : Score V) (p : Law V) :=
  p.avg fun a ↦ p.avg fun b ↦ p.avg fun c ↦ p.avg fun d ↦ p.avg fun x ↦ p.avg (f a b c d x)

theorem Score.mean_eq (f : Score V) (p : Law V) :
    (p.iid (Fin 6)).avg f.tuple = f.mean p := by
  rw [p.iid_snoc, p.iid_snoc, p.iid_snoc, p.iid_snoc, p.iid_snoc, p.iid_snoc]
  unfold tuple mean
  simp [Fin.snoc]

omit [Fintype V] in
theorem Score.snoc (f : Score V) (v : Fin 5 → V) (y : V) :
    f.tuple (Fin.snoc v y) = f (v 0) (v 1) (v 2) (v 3) (v 4) y := by
  simp [tuple, Fin.snoc]
  rfl

namespace Law
variable (p : Law V)

theorem avg_mul_right (f : V → ℝ) (x : ℝ) :
    p.avg (fun i ↦ f i * x) = p.avg f * x := by
  simp only [avg, ← mul_assoc, Finset.sum_mul]

/-- Independent pairs, sampled with replacement. -/
def pair : Law (V × V) where
  weight xy := p.weight xy.1 * p.weight xy.2
  nonneg xy := mul_nonneg (p.nonneg _) (p.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, p.total]

theorem pair_avg (f : V × V → ℝ) :
    p.pair.avg f = p.avg fun x ↦ p.avg fun y ↦ f (x,y) := by
  simp only [avg, pair, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Independent triples, sampled with replacement. -/
def triple : Law (V × V × V) where
  weight xyz := p.weight xyz.1 * p.pair.weight xyz.2
  nonneg xyz := mul_nonneg (p.nonneg _) (p.pair.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, p.total, p.pair.total]

theorem triple_avg (f : V × V × V → ℝ) :
    p.triple.avg f = p.avg fun x ↦ p.avg fun y ↦ p.avg fun z ↦ f (x,y,z) := by
  have eq : p.triple.avg f = p.avg fun x ↦ p.pair.avg fun yz ↦ f (x,yz) := by
    unfold avg
    rw [Fintype.sum_prod_type]
    simp only [triple, Finset.mul_sum, mul_assoc]
  simp only [eq, pair_avg]

end Law

namespace Graph

variable (G : Graph V)

/-- Ternary incidence, with zero also used on coincident draws. -/
def digit (x y : V) : ℕ := if G.arc x y then 1 else if G.arc y x then 2 else 0

omit [Fintype V] in
theorem digit_lt (x y : V) : G.digit x y < 3 := by unfold digit; split_ifs <;> decide

omit [Fintype V] in
theorem digit_eq {x y : V} {z : ℕ} (hz : z < 3)
    (h : z = 1 ↔ G.arc x y) (k : z = 2 ↔ G.arc y x) : z = G.digit x y := by
  unfold digit
  simp only [← h, ← k]
  split_ifs <;> omega

end Graph
end DirectedTriangle
