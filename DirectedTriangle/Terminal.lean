module
public import DirectedTriangle.Maps
public import DirectedTriangle.FirstUpper

/-! # Checking the last step of the first numerical test

Check all terminal sums in the kernel. To use this check as a score, one
must independently establish majorization and nonnegative expectation.
-/

@[expose] public section
namespace DirectedTriangle.Census
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

def firstTest := terminal del5 FirstUpper (2^190)

theorem first_0 : run firstTest 0 128 = true := by decide +kernel
theorem first_1 : run firstTest 128 128 = true := by decide +kernel
theorem first_2 : run firstTest 256 128 = true := by decide +kernel
theorem first_3 : run firstTest 384 128 = true := by decide +kernel
theorem first_4 : run firstTest 512 128 = true := by decide +kernel
theorem first_5 : run firstTest 640 128 = true := by decide +kernel
theorem first_6 : run firstTest 768 128 = true := by decide +kernel
theorem first_7 : run firstTest 896 128 = true := by decide +kernel
theorem first_8 : run firstTest 1024 128 = true := by decide +kernel
theorem first_9 : run firstTest 1152 128 = true := by decide +kernel
theorem first_10 : run firstTest 1280 128 = true := by decide +kernel
theorem first_11 : run firstTest 1408 128 = true := by decide +kernel
theorem first_12 : run firstTest 1536 128 = true := by decide +kernel
theorem first_13 : run firstTest 1664 128 = true := by decide +kernel
theorem first_14 : run firstTest 1792 128 = true := by decide +kernel
theorem first_15 : run firstTest 1920 128 = true := by decide +kernel
theorem first_16 : run firstTest 2048 128 = true := by decide +kernel
theorem first_17 : run firstTest 2176 128 = true := by decide +kernel
theorem first_18 : run firstTest 2304 128 = true := by decide +kernel
theorem first_19 : run firstTest 2432 128 = true := by decide +kernel
theorem first_20 : run firstTest 2560 128 = true := by decide +kernel
theorem first_21 : run firstTest 2688 128 = true := by decide +kernel
theorem first_22 : run firstTest 2816 128 = true := by decide +kernel
theorem first_23 : run firstTest 2944 128 = true := by decide +kernel
theorem first_24 : run firstTest 3072 128 = true := by decide +kernel
theorem first_25 : run firstTest 3200 128 = true := by decide +kernel
theorem first_26 : run firstTest 3328 128 = true := by decide +kernel
theorem first_27 : run firstTest 3456 128 = true := by decide +kernel
theorem first_28 : run firstTest 3584 128 = true := by decide +kernel
theorem first_29 : run firstTest 3712 128 = true := by decide +kernel
theorem first_30 : run firstTest 3840 128 = true := by decide +kernel
theorem first_31 : run firstTest 3968 128 = true := by decide +kernel
theorem first_32 : run firstTest 4096 128 = true := by decide +kernel
theorem first_33 : run firstTest 4224 128 = true := by decide +kernel
theorem first_34 : run firstTest 4352 128 = true := by decide +kernel
theorem first_35 : run firstTest 4480 128 = true := by decide +kernel
theorem first_36 : run firstTest 4608 128 = true := by decide +kernel
theorem first_37 : run firstTest 4736 128 = true := by decide +kernel
theorem first_38 : run firstTest 4864 128 = true := by decide +kernel
theorem first_39 : run firstTest 4992 128 = true := by decide +kernel
theorem first_40 : run firstTest 5120 128 = true := by decide +kernel
theorem first_41 : run firstTest 5248 128 = true := by decide +kernel
theorem first_42 : run firstTest 5376 128 = true := by decide +kernel
theorem first_43 : run firstTest 5504 128 = true := by decide +kernel
theorem first_44 : run firstTest 5632 128 = true := by decide +kernel
theorem first_45 : run firstTest 5760 128 = true := by decide +kernel
theorem first_46 : run firstTest 5888 128 = true := by decide +kernel
theorem first_47 : run firstTest 6016 128 = true := by decide +kernel
theorem first_48 : run firstTest 6144 128 = true := by decide +kernel
theorem first_49 : run firstTest 6272 128 = true := by decide +kernel
theorem first_50 : run firstTest 6400 128 = true := by decide +kernel
theorem first_51 : run firstTest 6528 55 = true := by decide +kernel

theorem first_ : Segment firstTest 0 6583 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge
    (merge (merge (merge (merge (merge (merge (merge (Segment.mk first_0)
    (Segment.mk first_1)) (Segment.mk first_2)) (Segment.mk first_3))
    (Segment.mk first_4)) (Segment.mk first_5)) (Segment.mk first_6))
    (Segment.mk first_7)) (Segment.mk first_8)) (Segment.mk first_9))
    (Segment.mk first_10)) (Segment.mk first_11)) (Segment.mk first_12))
    (Segment.mk first_13)) (Segment.mk first_14)) (Segment.mk first_15))
    (Segment.mk first_16)) (Segment.mk first_17)) (Segment.mk first_18))
    (Segment.mk first_19)) (Segment.mk first_20)) (Segment.mk first_21))
    (Segment.mk first_22)) (Segment.mk first_23)) (Segment.mk first_24))
    (Segment.mk first_25)) (Segment.mk first_26)) (Segment.mk first_27))
    (Segment.mk first_28)) (Segment.mk first_29)) (Segment.mk first_30))
    (Segment.mk first_31)) (Segment.mk first_32)) (Segment.mk first_33))
    (Segment.mk first_34)) (Segment.mk first_35)) (Segment.mk first_36))
    (Segment.mk first_37)) (Segment.mk first_38)) (Segment.mk first_39))
    (Segment.mk first_40)) (Segment.mk first_41)) (Segment.mk first_42))
    (Segment.mk first_43)) (Segment.mk first_44)) (Segment.mk first_45))
    (Segment.mk first_46)) (Segment.mk first_47)) (Segment.mk first_48))
    (Segment.mk first_49)) (Segment.mk first_50)) (Segment.mk
    first_51))

theorem first_terminal (k : ℕ) (hk : k < level6.size) :
    terminal del5 FirstUpper (2^190) k = true :=
  run_spec first_.proof k hk

theorem first_exclusion {V : Type} [Fintype V] {G : Graph V} (p : Law V)
    {f : (Fin 6 → V) → ℝ} (hf : Majorizes G f (2^190) FirstUpper)
    (he : 0 ≤ (p.iid (Fin 6)).avg f) : False :=
  p.exclude G level6 (six G) f (fun k hk _ hv ↦
    terminal_sound maps5 hf hk (first_terminal k hk) hv) he

end DirectedTriangle.Census
