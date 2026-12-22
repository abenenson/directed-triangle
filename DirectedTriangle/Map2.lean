module
public import DirectedTriangle.Map1

/-! # Verified deletion maps, block 2 -/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

theorem part2_0 : run sixMaps 1100 44 = true := by decide +kernel
theorem part2_1 : run sixMaps 1144 44 = true := by decide +kernel
theorem part2_2 : run sixMaps 1188 44 = true := by decide +kernel
theorem part2_3 : run sixMaps 1232 44 = true := by decide +kernel
theorem part2_4 : run sixMaps 1276 44 = true := by decide +kernel
theorem part2_5 : run sixMaps 1320 44 = true := by decide +kernel
theorem part2_6 : run sixMaps 1364 44 = true := by decide +kernel
theorem part2_7 : run sixMaps 1408 44 = true := by decide +kernel
theorem part2_8 : run sixMaps 1452 44 = true := by decide +kernel
theorem part2_9 : run sixMaps 1496 44 = true := by decide +kernel
theorem part2_10 : run sixMaps 1540 44 = true := by decide +kernel
theorem part2_11 : run sixMaps 1584 44 = true := by decide +kernel
theorem part2_12 : run sixMaps 1628 44 = true := by decide +kernel
theorem part2_13 : run sixMaps 1672 44 = true := by decide +kernel
theorem part2_14 : run sixMaps 1716 44 = true := by decide +kernel
theorem part2_15 : run sixMaps 1760 44 = true := by decide +kernel
theorem part2_16 : run sixMaps 1804 44 = true := by decide +kernel
theorem part2_17 : run sixMaps 1848 44 = true := by decide +kernel
theorem part2_18 : run sixMaps 1892 44 = true := by decide +kernel
theorem part2_19 : run sixMaps 1936 44 = true := by decide +kernel
theorem part2_20 : run sixMaps 1980 44 = true := by decide +kernel
theorem part2_21 : run sixMaps 2024 44 = true := by decide +kernel
theorem part2_22 : run sixMaps 2068 44 = true := by decide +kernel
theorem part2_23 : run sixMaps 2112 44 = true := by decide +kernel
theorem part2_24 : run sixMaps 2156 44 = true := by decide +kernel

theorem part2_ : Segment sixMaps 1100 1100 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (Segment.mk part2_0) (Segment.mk part2_1)) (Segment.mk
    part2_2)) (Segment.mk part2_3)) (Segment.mk part2_4)) (Segment.mk part2_5))
    (Segment.mk part2_6)) (Segment.mk part2_7)) (Segment.mk part2_8))
    (Segment.mk part2_9)) (Segment.mk part2_10)) (Segment.mk part2_11))
    (Segment.mk part2_12)) (Segment.mk part2_13)) (Segment.mk part2_14))
    (Segment.mk part2_15)) (Segment.mk part2_16)) (Segment.mk part2_17))
    (Segment.mk part2_18)) (Segment.mk part2_19)) (Segment.mk part2_20))
    (Segment.mk part2_21)) (Segment.mk part2_22)) (Segment.mk part2_23))
    (Segment.mk part2_24))

end DirectedTriangle.Census
