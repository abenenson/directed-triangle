module
public import DirectedTriangle.Maps
public import DirectedTriangle.DensityUpper

/-! # Checking the last step of the density numerical test

Check all terminal sums in the kernel. To use this check as a score, one
must independently establish majorization and nonnegative expectation.
-/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

/-- A uniform lower bound on the slack of every six-term comparison. -/
def densityMargin : ℕ := 1018 * 10^42

def densityTotal (k : ℕ) : ℕ :=
  total (fun j ↦ DensityUpper (parent (del5 k j)) (columnId (del5 k j))) 6

def densityTest (k : ℕ) := Nat.ble (densityTotal k + densityMargin) (6 * 2^190)

theorem density_0 : run densityTest 0 128 = true := by decide +kernel
theorem density_1 : run densityTest 128 128 = true := by decide +kernel
theorem density_2 : run densityTest 256 128 = true := by decide +kernel
theorem density_3 : run densityTest 384 128 = true := by decide +kernel
theorem density_4 : run densityTest 512 128 = true := by decide +kernel
theorem density_5 : run densityTest 640 128 = true := by decide +kernel
theorem density_6 : run densityTest 768 128 = true := by decide +kernel
theorem density_7 : run densityTest 896 128 = true := by decide +kernel
theorem density_8 : run densityTest 1024 128 = true := by decide +kernel
theorem density_9 : run densityTest 1152 128 = true := by decide +kernel
theorem density_10 : run densityTest 1280 128 = true := by decide +kernel
theorem density_11 : run densityTest 1408 128 = true := by decide +kernel
theorem density_12 : run densityTest 1536 128 = true := by decide +kernel
theorem density_13 : run densityTest 1664 128 = true := by decide +kernel
theorem density_14 : run densityTest 1792 128 = true := by decide +kernel
theorem density_15 : run densityTest 1920 128 = true := by decide +kernel
theorem density_16 : run densityTest 2048 128 = true := by decide +kernel
theorem density_17 : run densityTest 2176 128 = true := by decide +kernel
theorem density_18 : run densityTest 2304 128 = true := by decide +kernel
theorem density_19 : run densityTest 2432 128 = true := by decide +kernel
theorem density_20 : run densityTest 2560 128 = true := by decide +kernel
theorem density_21 : run densityTest 2688 128 = true := by decide +kernel
theorem density_22 : run densityTest 2816 128 = true := by decide +kernel
theorem density_23 : run densityTest 2944 128 = true := by decide +kernel
theorem density_24 : run densityTest 3072 128 = true := by decide +kernel
theorem density_25 : run densityTest 3200 128 = true := by decide +kernel
theorem density_26 : run densityTest 3328 128 = true := by decide +kernel
theorem density_27 : run densityTest 3456 128 = true := by decide +kernel
theorem density_28 : run densityTest 3584 128 = true := by decide +kernel
theorem density_29 : run densityTest 3712 128 = true := by decide +kernel
theorem density_30 : run densityTest 3840 128 = true := by decide +kernel
theorem density_31 : run densityTest 3968 128 = true := by decide +kernel
theorem density_32 : run densityTest 4096 128 = true := by decide +kernel
theorem density_33 : run densityTest 4224 128 = true := by decide +kernel
theorem density_34 : run densityTest 4352 128 = true := by decide +kernel
theorem density_35 : run densityTest 4480 128 = true := by decide +kernel
theorem density_36 : run densityTest 4608 128 = true := by decide +kernel
theorem density_37 : run densityTest 4736 128 = true := by decide +kernel
theorem density_38 : run densityTest 4864 128 = true := by decide +kernel
theorem density_39 : run densityTest 4992 128 = true := by decide +kernel
theorem density_40 : run densityTest 5120 128 = true := by decide +kernel
theorem density_41 : run densityTest 5248 128 = true := by decide +kernel
theorem density_42 : run densityTest 5376 128 = true := by decide +kernel
theorem density_43 : run densityTest 5504 128 = true := by decide +kernel
theorem density_44 : run densityTest 5632 128 = true := by decide +kernel
theorem density_45 : run densityTest 5760 128 = true := by decide +kernel
theorem density_46 : run densityTest 5888 128 = true := by decide +kernel
theorem density_47 : run densityTest 6016 128 = true := by decide +kernel
theorem density_48 : run densityTest 6144 128 = true := by decide +kernel
theorem density_49 : run densityTest 6272 128 = true := by decide +kernel
theorem density_50 : run densityTest 6400 128 = true := by decide +kernel
theorem density_51 : run densityTest 6528 55 = true := by decide +kernel

theorem density_ : Segment densityTest 0 6583 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (Segment.mk density_0)
    (Segment.mk density_1)) (Segment.mk density_2)) (Segment.mk density_3))
    (Segment.mk density_4)) (Segment.mk density_5)) (Segment.mk density_6))
    (Segment.mk density_7)) (Segment.mk density_8)) (Segment.mk density_9))
    (Segment.mk density_10)) (Segment.mk density_11)) (Segment.mk density_12))
    (Segment.mk density_13)) (Segment.mk density_14)) (Segment.mk density_15))
    (Segment.mk density_16)) (Segment.mk density_17)) (Segment.mk density_18))
    (Segment.mk density_19)) (Segment.mk density_20)) (Segment.mk density_21))
    (Segment.mk density_22)) (Segment.mk density_23)) (Segment.mk density_24))
    (Segment.mk density_25)) (Segment.mk density_26)) (Segment.mk density_27))
    (Segment.mk density_28)) (Segment.mk density_29)) (Segment.mk density_30))
    (Segment.mk density_31)) (Segment.mk density_32)) (Segment.mk density_33))
    (Segment.mk density_34)) (Segment.mk density_35)) (Segment.mk density_36))
    (Segment.mk density_37)) (Segment.mk density_38)) (Segment.mk density_39))
    (Segment.mk density_40)) (Segment.mk density_41)) (Segment.mk density_42))
    (Segment.mk density_43)) (Segment.mk density_44)) (Segment.mk density_45))
    (Segment.mk density_46)) (Segment.mk density_47)) (Segment.mk density_48))
    (Segment.mk density_49)) (Segment.mk density_50)) (Segment.mk
    density_51))

theorem density_slack (k : ℕ) (hk : k < level6.size) :
    densityTotal k + densityMargin ≤ 6 * 2^190 :=
  Nat.ble_eq.mp (run_spec density_.proof k hk)

theorem density_terminal (k : ℕ) (hk : k < level6.size) :
    terminal del5 DensityUpper (2^190) k = true := by
  have h := density_slack k hk
  have hp : 0 < densityMargin := by decide
  exact Nat.blt_eq.mpr ((Nat.lt_add_of_pos_right hp).trans_le h)

theorem density_exclusion {V : Type} [Fintype V] {G : Graph V} (p : Law V)
    {f : (Fin 6 → V) → ℝ} (hf : Majorizes G f (2^190) DensityUpper)
    (he : 0 ≤ (p.iid (Fin 6)).avg f) : False :=
  p.exclude G level6 (six G) f (fun k hk _ hv ↦
    terminal_sound maps5 hf hk (density_terminal k hk) hv) he

end DirectedTriangle.Census
