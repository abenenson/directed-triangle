module
public import DirectedTriangle.DeletionData

/-! # Bounded blocks for numerical checks -/

@[expose] public section
namespace DirectedTriangle.Census

/-- Accumulate consecutive finite checks without reducing earlier proofs. -/
theorem append {p : ℕ → Bool} {u v : ℕ}
    (l : every p u = true) (r : every (fun i ↦ p (u + i)) v = true) :
    every p (u + v) = true := by
  induction v with
  | zero => exact l
  | succ v ih =>
    rw [every, Bool.and_eq_true] at r
    rw [Nat.add_succ, every, Bool.and_eq_true]
    exact ⟨r.1, ih r.2⟩

/-- Check a consecutive block with an arbitrary offset. -/
def run (p : ℕ → Bool) (u v : ℕ) := every (fun i ↦ p (u + i)) v

theorem run_join {p : ℕ → Bool} {u v w : ℕ} (l : run p u v = true)
    (r : run p (u + v) w = true) : run p u (v + w) = true := by
  unfold run at *
  apply append l
  simpa only [Nat.add_assoc] using r

theorem run_spec {p : ℕ → Bool} {v : ℕ} (h : run p 0 v = true) : ∀ i < v, p i = true := by
  simpa using every_spec h

/-- All six deletions at one representative. -/
def sixMaps (k : ℕ) := every (fun i ↦ peel level5 5 (level6.get k) i (del5 k i)) 6

/-- All five deletions at one representative. -/
def fiveMaps (k : ℕ) := every (fun i ↦ peel level4 4 (level5.get k) i (del4 k i)) 5

end DirectedTriangle.Census
