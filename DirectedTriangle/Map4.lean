module
public import DirectedTriangle.Map3

/-! # Verified deletion maps, block 4 -/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

theorem part4_0 : run sixMaps 3300 44 = true := by decide +kernel
theorem part4_1 : run sixMaps 3344 44 = true := by decide +kernel
theorem part4_2 : run sixMaps 3388 44 = true := by decide +kernel
theorem part4_3 : run sixMaps 3432 44 = true := by decide +kernel
theorem part4_4 : run sixMaps 3476 44 = true := by decide +kernel
theorem part4_5 : run sixMaps 3520 44 = true := by decide +kernel
theorem part4_6 : run sixMaps 3564 44 = true := by decide +kernel
theorem part4_7 : run sixMaps 3608 44 = true := by decide +kernel
theorem part4_8 : run sixMaps 3652 44 = true := by decide +kernel
theorem part4_9 : run sixMaps 3696 44 = true := by decide +kernel
theorem part4_10 : run sixMaps 3740 44 = true := by decide +kernel
theorem part4_11 : run sixMaps 3784 44 = true := by decide +kernel
theorem part4_12 : run sixMaps 3828 44 = true := by decide +kernel
theorem part4_13 : run sixMaps 3872 44 = true := by decide +kernel
theorem part4_14 : run sixMaps 3916 44 = true := by decide +kernel
theorem part4_15 : run sixMaps 3960 44 = true := by decide +kernel
theorem part4_16 : run sixMaps 4004 44 = true := by decide +kernel
theorem part4_17 : run sixMaps 4048 44 = true := by decide +kernel
theorem part4_18 : run sixMaps 4092 44 = true := by decide +kernel
theorem part4_19 : run sixMaps 4136 44 = true := by decide +kernel
theorem part4_20 : run sixMaps 4180 44 = true := by decide +kernel
theorem part4_21 : run sixMaps 4224 44 = true := by decide +kernel
theorem part4_22 : run sixMaps 4268 44 = true := by decide +kernel
theorem part4_23 : run sixMaps 4312 44 = true := by decide +kernel
theorem part4_24 : run sixMaps 4356 44 = true := by decide +kernel

theorem part4_ : Segment sixMaps 3300 1100 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (Segment.mk part4_0) (Segment.mk part4_1)) (Segment.mk
    part4_2)) (Segment.mk part4_3)) (Segment.mk part4_4)) (Segment.mk part4_5))
    (Segment.mk part4_6)) (Segment.mk part4_7)) (Segment.mk part4_8))
    (Segment.mk part4_9)) (Segment.mk part4_10)) (Segment.mk part4_11))
    (Segment.mk part4_12)) (Segment.mk part4_13)) (Segment.mk part4_14))
    (Segment.mk part4_15)) (Segment.mk part4_16)) (Segment.mk part4_17))
    (Segment.mk part4_18)) (Segment.mk part4_19)) (Segment.mk part4_20))
    (Segment.mk part4_21)) (Segment.mk part4_22)) (Segment.mk part4_23))
    (Segment.mk part4_24))

end DirectedTriangle.Census
