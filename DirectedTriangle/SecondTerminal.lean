module
public import DirectedTriangle.Maps
public import DirectedTriangle.SecondUpper

/-! # Checking the last step of the second numerical test

Check all terminal sums in the kernel. To use this check as a score, one
must independently establish majorization and nonnegative expectation.
-/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

def secondTest := terminal del5 SecondUpper (2^190)

theorem second_0 : run secondTest 0 128 = true := by decide +kernel
theorem second_1 : run secondTest 128 128 = true := by decide +kernel
theorem second_2 : run secondTest 256 128 = true := by decide +kernel
theorem second_3 : run secondTest 384 128 = true := by decide +kernel
theorem second_4 : run secondTest 512 128 = true := by decide +kernel
theorem second_5 : run secondTest 640 128 = true := by decide +kernel
theorem second_6 : run secondTest 768 128 = true := by decide +kernel
theorem second_7 : run secondTest 896 128 = true := by decide +kernel
theorem second_8 : run secondTest 1024 128 = true := by decide +kernel
theorem second_9 : run secondTest 1152 128 = true := by decide +kernel
theorem second_10 : run secondTest 1280 128 = true := by decide +kernel
theorem second_11 : run secondTest 1408 128 = true := by decide +kernel
theorem second_12 : run secondTest 1536 128 = true := by decide +kernel
theorem second_13 : run secondTest 1664 128 = true := by decide +kernel
theorem second_14 : run secondTest 1792 128 = true := by decide +kernel
theorem second_15 : run secondTest 1920 128 = true := by decide +kernel
theorem second_16 : run secondTest 2048 128 = true := by decide +kernel
theorem second_17 : run secondTest 2176 128 = true := by decide +kernel
theorem second_18 : run secondTest 2304 128 = true := by decide +kernel
theorem second_19 : run secondTest 2432 128 = true := by decide +kernel
theorem second_20 : run secondTest 2560 128 = true := by decide +kernel
theorem second_21 : run secondTest 2688 128 = true := by decide +kernel
theorem second_22 : run secondTest 2816 128 = true := by decide +kernel
theorem second_23 : run secondTest 2944 128 = true := by decide +kernel
theorem second_24 : run secondTest 3072 128 = true := by decide +kernel
theorem second_25 : run secondTest 3200 128 = true := by decide +kernel
theorem second_26 : run secondTest 3328 128 = true := by decide +kernel
theorem second_27 : run secondTest 3456 128 = true := by decide +kernel
theorem second_28 : run secondTest 3584 128 = true := by decide +kernel
theorem second_29 : run secondTest 3712 128 = true := by decide +kernel
theorem second_30 : run secondTest 3840 128 = true := by decide +kernel
theorem second_31 : run secondTest 3968 128 = true := by decide +kernel
theorem second_32 : run secondTest 4096 128 = true := by decide +kernel
theorem second_33 : run secondTest 4224 128 = true := by decide +kernel
theorem second_34 : run secondTest 4352 128 = true := by decide +kernel
theorem second_35 : run secondTest 4480 128 = true := by decide +kernel
theorem second_36 : run secondTest 4608 128 = true := by decide +kernel
theorem second_37 : run secondTest 4736 128 = true := by decide +kernel
theorem second_38 : run secondTest 4864 128 = true := by decide +kernel
theorem second_39 : run secondTest 4992 128 = true := by decide +kernel
theorem second_40 : run secondTest 5120 128 = true := by decide +kernel
theorem second_41 : run secondTest 5248 128 = true := by decide +kernel
theorem second_42 : run secondTest 5376 128 = true := by decide +kernel
theorem second_43 : run secondTest 5504 128 = true := by decide +kernel
theorem second_44 : run secondTest 5632 128 = true := by decide +kernel
theorem second_45 : run secondTest 5760 128 = true := by decide +kernel
theorem second_46 : run secondTest 5888 128 = true := by decide +kernel
theorem second_47 : run secondTest 6016 128 = true := by decide +kernel
theorem second_48 : run secondTest 6144 128 = true := by decide +kernel
theorem second_49 : run secondTest 6272 128 = true := by decide +kernel
theorem second_50 : run secondTest 6400 128 = true := by decide +kernel
theorem second_51 : run secondTest 6528 55 = true := by decide +kernel

theorem second_ : Segment secondTest 0 6583 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (Segment.mk second_0)
    (Segment.mk second_1)) (Segment.mk second_2)) (Segment.mk second_3))
    (Segment.mk second_4)) (Segment.mk second_5)) (Segment.mk second_6))
    (Segment.mk second_7)) (Segment.mk second_8)) (Segment.mk second_9))
    (Segment.mk second_10)) (Segment.mk second_11)) (Segment.mk second_12))
    (Segment.mk second_13)) (Segment.mk second_14)) (Segment.mk second_15))
    (Segment.mk second_16)) (Segment.mk second_17)) (Segment.mk second_18))
    (Segment.mk second_19)) (Segment.mk second_20)) (Segment.mk second_21))
    (Segment.mk second_22)) (Segment.mk second_23)) (Segment.mk second_24))
    (Segment.mk second_25)) (Segment.mk second_26)) (Segment.mk second_27))
    (Segment.mk second_28)) (Segment.mk second_29)) (Segment.mk second_30))
    (Segment.mk second_31)) (Segment.mk second_32)) (Segment.mk second_33))
    (Segment.mk second_34)) (Segment.mk second_35)) (Segment.mk second_36))
    (Segment.mk second_37)) (Segment.mk second_38)) (Segment.mk second_39))
    (Segment.mk second_40)) (Segment.mk second_41)) (Segment.mk second_42))
    (Segment.mk second_43)) (Segment.mk second_44)) (Segment.mk second_45))
    (Segment.mk second_46)) (Segment.mk second_47)) (Segment.mk second_48))
    (Segment.mk second_49)) (Segment.mk second_50)) (Segment.mk
    second_51))

theorem second_terminal (k : ℕ) (hk : k < level6.size) :
    terminal del5 SecondUpper (2^190) k = true :=
  run_spec second_.proof k hk

theorem second_exclusion {V : Type} [Fintype V] {G : Graph V} (p : Law V)
    {f : (Fin 6 → V) → ℝ} (hf : Majorizes G f (2^190) SecondUpper)
    (he : 0 ≤ (p.iid (Fin 6)).avg f) : False :=
  p.exclude G level6 (six G) f (fun k hk _ hv ↦
    terminal_sound maps5 hf hk (second_terminal k hk) hv) he

end DirectedTriangle.Census
