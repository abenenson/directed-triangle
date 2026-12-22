module
public import DirectedTriangle.Map6

/-! # Complete deletion-map checks -/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

theorem prefix_0 : run fiveMaps 0 48 = true := by decide +kernel
theorem prefix_1 : run fiveMaps 48 48 = true := by decide +kernel
theorem prefix_2 : run fiveMaps 96 48 = true := by decide +kernel
theorem prefix_3 : run fiveMaps 144 48 = true := by decide +kernel
theorem prefix_4 : run fiveMaps 192 48 = true := by decide +kernel
theorem prefix_5 : run fiveMaps 240 48 = true := by decide +kernel
theorem prefix_6 : run fiveMaps 288 29 = true := by decide +kernel

theorem prefix_ : Segment fiveMaps 0 317 :=
  (merge (merge (merge (merge (merge (merge (Segment.mk prefix_0) (Segment.mk
    prefix_1)) (Segment.mk prefix_2)) (Segment.mk prefix_3)) (Segment.mk
    prefix_4)) (Segment.mk prefix_5)) (Segment.mk prefix_6))

theorem maps4 : Maps level4 level5 4 del4 := by
  intro k hk
  exact every_spec (run_spec prefix_.proof k hk)

theorem maps5 : Maps level5 level6 5 del5 := by
  have all : Segment sixMaps 0 6583 :=
    merge (merge (merge (merge (merge part1_ part2_) part3_) part4_) part5_) part6_
  intro k hk
  exact every_spec (run_spec all.proof k hk)

end DirectedTriangle.Census
