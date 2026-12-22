module
public import DirectedTriangle.Map2

/-! # Verified deletion maps, block 3 -/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

theorem part3_0 : run sixMaps 2200 44 = true := by decide +kernel
theorem part3_1 : run sixMaps 2244 44 = true := by decide +kernel
theorem part3_2 : run sixMaps 2288 44 = true := by decide +kernel
theorem part3_3 : run sixMaps 2332 44 = true := by decide +kernel
theorem part3_4 : run sixMaps 2376 44 = true := by decide +kernel
theorem part3_5 : run sixMaps 2420 44 = true := by decide +kernel
theorem part3_6 : run sixMaps 2464 44 = true := by decide +kernel
theorem part3_7 : run sixMaps 2508 44 = true := by decide +kernel
theorem part3_8 : run sixMaps 2552 44 = true := by decide +kernel
theorem part3_9 : run sixMaps 2596 44 = true := by decide +kernel
theorem part3_10 : run sixMaps 2640 44 = true := by decide +kernel
theorem part3_11 : run sixMaps 2684 44 = true := by decide +kernel
theorem part3_12 : run sixMaps 2728 44 = true := by decide +kernel
theorem part3_13 : run sixMaps 2772 44 = true := by decide +kernel
theorem part3_14 : run sixMaps 2816 44 = true := by decide +kernel
theorem part3_15 : run sixMaps 2860 44 = true := by decide +kernel
theorem part3_16 : run sixMaps 2904 44 = true := by decide +kernel
theorem part3_17 : run sixMaps 2948 44 = true := by decide +kernel
theorem part3_18 : run sixMaps 2992 44 = true := by decide +kernel
theorem part3_19 : run sixMaps 3036 44 = true := by decide +kernel
theorem part3_20 : run sixMaps 3080 44 = true := by decide +kernel
theorem part3_21 : run sixMaps 3124 44 = true := by decide +kernel
theorem part3_22 : run sixMaps 3168 44 = true := by decide +kernel
theorem part3_23 : run sixMaps 3212 44 = true := by decide +kernel
theorem part3_24 : run sixMaps 3256 44 = true := by decide +kernel

theorem part3_ : Segment sixMaps 2200 1100 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (Segment.mk part3_0) (Segment.mk part3_1)) (Segment.mk
    part3_2)) (Segment.mk part3_3)) (Segment.mk part3_4)) (Segment.mk part3_5))
    (Segment.mk part3_6)) (Segment.mk part3_7)) (Segment.mk part3_8))
    (Segment.mk part3_9)) (Segment.mk part3_10)) (Segment.mk part3_11))
    (Segment.mk part3_12)) (Segment.mk part3_13)) (Segment.mk part3_14))
    (Segment.mk part3_15)) (Segment.mk part3_16)) (Segment.mk part3_17))
    (Segment.mk part3_18)) (Segment.mk part3_19)) (Segment.mk part3_20))
    (Segment.mk part3_21)) (Segment.mk part3_22)) (Segment.mk part3_23))
    (Segment.mk part3_24))

end DirectedTriangle.Census
