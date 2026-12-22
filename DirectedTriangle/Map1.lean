module
public import DirectedTriangle.Blocks

/-! # Verified deletion maps, block 1 -/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

/-- Retain indices at the head of the proposition for inexpensive joining. -/
structure Segment (p : ℕ → Bool) (u v : ℕ) : Prop where
  proof : run p u v = true

theorem merge {p : ℕ → Bool} {x n m : ℕ} (a : Segment p x n) (b : Segment p (x+n) m) :
    Segment p x (n + m) := ⟨run_join a.proof b.proof⟩

theorem part1_0 : run sixMaps 0 44 = true := by decide +kernel
theorem part1_1 : run sixMaps 44 44 = true := by decide +kernel
theorem part1_2 : run sixMaps 88 44 = true := by decide +kernel
theorem part1_3 : run sixMaps 132 44 = true := by decide +kernel
theorem part1_4 : run sixMaps 176 44 = true := by decide +kernel
theorem part1_5 : run sixMaps 220 44 = true := by decide +kernel
theorem part1_6 : run sixMaps 264 44 = true := by decide +kernel
theorem part1_7 : run sixMaps 308 44 = true := by decide +kernel
theorem part1_8 : run sixMaps 352 44 = true := by decide +kernel
theorem part1_9 : run sixMaps 396 44 = true := by decide +kernel
theorem part1_10 : run sixMaps 440 44 = true := by decide +kernel
theorem part1_11 : run sixMaps 484 44 = true := by decide +kernel
theorem part1_12 : run sixMaps 528 44 = true := by decide +kernel
theorem part1_13 : run sixMaps 572 44 = true := by decide +kernel
theorem part1_14 : run sixMaps 616 44 = true := by decide +kernel
theorem part1_15 : run sixMaps 660 44 = true := by decide +kernel
theorem part1_16 : run sixMaps 704 44 = true := by decide +kernel
theorem part1_17 : run sixMaps 748 44 = true := by decide +kernel
theorem part1_18 : run sixMaps 792 44 = true := by decide +kernel
theorem part1_19 : run sixMaps 836 44 = true := by decide +kernel
theorem part1_20 : run sixMaps 880 44 = true := by decide +kernel
theorem part1_21 : run sixMaps 924 44 = true := by decide +kernel
theorem part1_22 : run sixMaps 968 44 = true := by decide +kernel
theorem part1_23 : run sixMaps 1012 44 = true := by decide +kernel
theorem part1_24 : run sixMaps 1056 44 = true := by decide +kernel

theorem part1_ : Segment sixMaps 0 1100 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (Segment.mk part1_0) (Segment.mk part1_1)) (Segment.mk
    part1_2)) (Segment.mk part1_3)) (Segment.mk part1_4)) (Segment.mk part1_5))
    (Segment.mk part1_6)) (Segment.mk part1_7)) (Segment.mk part1_8))
    (Segment.mk part1_9)) (Segment.mk part1_10)) (Segment.mk part1_11))
    (Segment.mk part1_12)) (Segment.mk part1_13)) (Segment.mk part1_14))
    (Segment.mk part1_15)) (Segment.mk part1_16)) (Segment.mk part1_17))
    (Segment.mk part1_18)) (Segment.mk part1_19)) (Segment.mk part1_20))
    (Segment.mk part1_21)) (Segment.mk part1_22)) (Segment.mk part1_23))
    (Segment.mk part1_24))

end DirectedTriangle.Census
