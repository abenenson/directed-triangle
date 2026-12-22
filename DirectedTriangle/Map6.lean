module
public import DirectedTriangle.Map5

/-! # Verified deletion maps, block 6 -/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

theorem part6_0 : run sixMaps 5500 44 = true := by decide +kernel
theorem part6_1 : run sixMaps 5544 44 = true := by decide +kernel
theorem part6_2 : run sixMaps 5588 44 = true := by decide +kernel
theorem part6_3 : run sixMaps 5632 44 = true := by decide +kernel
theorem part6_4 : run sixMaps 5676 44 = true := by decide +kernel
theorem part6_5 : run sixMaps 5720 44 = true := by decide +kernel
theorem part6_6 : run sixMaps 5764 44 = true := by decide +kernel
theorem part6_7 : run sixMaps 5808 44 = true := by decide +kernel
theorem part6_8 : run sixMaps 5852 44 = true := by decide +kernel
theorem part6_9 : run sixMaps 5896 44 = true := by decide +kernel
theorem part6_10 : run sixMaps 5940 44 = true := by decide +kernel
theorem part6_11 : run sixMaps 5984 44 = true := by decide +kernel
theorem part6_12 : run sixMaps 6028 44 = true := by decide +kernel
theorem part6_13 : run sixMaps 6072 44 = true := by decide +kernel
theorem part6_14 : run sixMaps 6116 44 = true := by decide +kernel
theorem part6_15 : run sixMaps 6160 44 = true := by decide +kernel
theorem part6_16 : run sixMaps 6204 44 = true := by decide +kernel
theorem part6_17 : run sixMaps 6248 44 = true := by decide +kernel
theorem part6_18 : run sixMaps 6292 44 = true := by decide +kernel
theorem part6_19 : run sixMaps 6336 44 = true := by decide +kernel
theorem part6_20 : run sixMaps 6380 44 = true := by decide +kernel
theorem part6_21 : run sixMaps 6424 44 = true := by decide +kernel
theorem part6_22 : run sixMaps 6468 44 = true := by decide +kernel
theorem part6_23 : run sixMaps 6512 44 = true := by decide +kernel
theorem part6_24 : run sixMaps 6556 27 = true := by decide +kernel

theorem part6_ : Segment sixMaps 5500 1083 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (Segment.mk part6_0) (Segment.mk part6_1)) (Segment.mk
    part6_2)) (Segment.mk part6_3)) (Segment.mk part6_4)) (Segment.mk part6_5))
    (Segment.mk part6_6)) (Segment.mk part6_7)) (Segment.mk part6_8))
    (Segment.mk part6_9)) (Segment.mk part6_10)) (Segment.mk part6_11))
    (Segment.mk part6_12)) (Segment.mk part6_13)) (Segment.mk part6_14))
    (Segment.mk part6_15)) (Segment.mk part6_16)) (Segment.mk part6_17))
    (Segment.mk part6_18)) (Segment.mk part6_19)) (Segment.mk part6_20))
    (Segment.mk part6_21)) (Segment.mk part6_22)) (Segment.mk part6_23))
    (Segment.mk part6_24))

end DirectedTriangle.Census
