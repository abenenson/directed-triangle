module
public import DirectedTriangle.Map4

/-! # Verified deletion maps, block 5 -/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

theorem part5_0 : run sixMaps 4400 44 = true := by decide +kernel
theorem part5_1 : run sixMaps 4444 44 = true := by decide +kernel
theorem part5_2 : run sixMaps 4488 44 = true := by decide +kernel
theorem part5_3 : run sixMaps 4532 44 = true := by decide +kernel
theorem part5_4 : run sixMaps 4576 44 = true := by decide +kernel
theorem part5_5 : run sixMaps 4620 44 = true := by decide +kernel
theorem part5_6 : run sixMaps 4664 44 = true := by decide +kernel
theorem part5_7 : run sixMaps 4708 44 = true := by decide +kernel
theorem part5_8 : run sixMaps 4752 44 = true := by decide +kernel
theorem part5_9 : run sixMaps 4796 44 = true := by decide +kernel
theorem part5_10 : run sixMaps 4840 44 = true := by decide +kernel
theorem part5_11 : run sixMaps 4884 44 = true := by decide +kernel
theorem part5_12 : run sixMaps 4928 44 = true := by decide +kernel
theorem part5_13 : run sixMaps 4972 44 = true := by decide +kernel
theorem part5_14 : run sixMaps 5016 44 = true := by decide +kernel
theorem part5_15 : run sixMaps 5060 44 = true := by decide +kernel
theorem part5_16 : run sixMaps 5104 44 = true := by decide +kernel
theorem part5_17 : run sixMaps 5148 44 = true := by decide +kernel
theorem part5_18 : run sixMaps 5192 44 = true := by decide +kernel
theorem part5_19 : run sixMaps 5236 44 = true := by decide +kernel
theorem part5_20 : run sixMaps 5280 44 = true := by decide +kernel
theorem part5_21 : run sixMaps 5324 44 = true := by decide +kernel
theorem part5_22 : run sixMaps 5368 44 = true := by decide +kernel
theorem part5_23 : run sixMaps 5412 44 = true := by decide +kernel
theorem part5_24 : run sixMaps 5456 44 = true := by decide +kernel

theorem part5_ : Segment sixMaps 4400 1100 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (Segment.mk part5_0) (Segment.mk part5_1)) (Segment.mk
    part5_2)) (Segment.mk part5_3)) (Segment.mk part5_4)) (Segment.mk part5_5))
    (Segment.mk part5_6)) (Segment.mk part5_7)) (Segment.mk part5_8))
    (Segment.mk part5_9)) (Segment.mk part5_10)) (Segment.mk part5_11))
    (Segment.mk part5_12)) (Segment.mk part5_13)) (Segment.mk part5_14))
    (Segment.mk part5_15)) (Segment.mk part5_16)) (Segment.mk part5_17))
    (Segment.mk part5_18)) (Segment.mk part5_19)) (Segment.mk part5_20))
    (Segment.mk part5_21)) (Segment.mk part5_22)) (Segment.mk part5_23))
    (Segment.mk part5_24))

end DirectedTriangle.Census
