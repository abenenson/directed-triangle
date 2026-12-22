module
public import DirectedTriangle.Signed

/-! # Projecting packed arrays to a common column

A square may ignore some of the five arcs to the last draw. A row
projection repeats the same short block once per ignored assignment.
-/

@[expose] public section
namespace DirectedTriangle.Census
open Lanes (get get_const get_shift ones)

variable {w i n k m : ℕ}

theorem get_trim (hi : i < n) (v : ℕ) :
    get w (v % Lanes.base w ^ n) i = get w v i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  rw [Lanes.get, Lanes.get, Nat.succ_eq_add_one, add_assoc, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : 1+j ≠ 0))]

theorem regroup (hn : 0 < n) (v : ℕ) :
    get w v i = get w (get (w*n) v (i/n)) (i%n) := by
  have e : Lanes.base (w*n) = Lanes.base w ^ n := Nat.pow_mul _ _ _
  have h : get (w*n) v (i/n) =
      (v / Lanes.base w ^ (n*(i/n))) % Lanes.base w ^ n := by
    rw [Lanes.get, e, pow_mul]
  rw [h, get_trim (Nat.mod_lt _ hn), Lanes.get, Lanes.get, Nat.div_div_eq_div_mul,
    ← pow_add, Nat.div_add_mod]

/-- Clip a consecutive interval of columns. -/
def clip (v a n : ℕ) := (v >>> (radix*a)) &&& low n

theorem clip_eq (v a n : ℕ) :
    clip v a n = (v / Lanes.base radix ^ a) % Lanes.base (radix*n) := by
  rw [clip, low, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul _ radix a]
  rfl

theorem clip_lt (v a n : ℕ) : clip v a n < Lanes.base (radix*n) := by
  rw [clip_eq]
  exact Nat.mod_lt _ (Lanes.positive _)

theorem get_clip (hi : i < n) (v a : ℕ) :
    get radix (clip v a n) i = get radix v (a+i) := by
  rw [clip_eq, show Lanes.base (radix*n) = Lanes.base radix ^ n from Nat.pow_mul _ _ _,
    get_trim hi, Lanes.get, Lanes.get, Nat.div_div_eq_div_mul, pow_add]

/-- Take m successive blocks of n entries at a, repeating each k times. -/
def project (n k m a v : ℕ) : ℕ :=
  pack (1 <<< (radix*(n*k))) (fun j ↦
    clip (clip v (a + j*n) n * ones (radix*n) k) 0 (n*k)) m

theorem get_project (hi : i < n*k*m) (v a : ℕ) :
    get radix (project n k m a v) i =
      get radix v (a + i / (n*k) * n + i % n) := by
  have hm : 0 < n*k := Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul] at hi; omega)
  have hn : 0 < n := Nat.pos_of_mul_pos_right hm
  have he := Nat.mod_lt i hm
  have hj : i / (n*k) < m := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm])
  have hl : (i % (n*k)) / n < k :=
    (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [mul_comm k n])
  have hw : 0 < radix*n := Nat.mul_pos (by decide) hn
  rw [regroup hm, project, Nat.shiftLeft_eq, one_mul,
    show 2^(radix*(n*k)) = Lanes.base (radix*(n*k)) from rfl]
  have h : ∀ f : ℕ → ℕ, (∀ j, f j < Lanes.base (radix*(n*k))) →
      get (radix*(n*k)) (pack (Lanes.base (radix*(n*k))) f m) (i/(n*k)) =
        f (i/(n*k)) := fun _ hf ↦ unpack hj hf
  rw [h _ (fun _ ↦ clip_lt _ _ _), get_clip he, zero_add, regroup hn,
    get_const hw hl (clip_lt _ _ _), Nat.mod_mul_right_mod, get_clip (Nat.mod_lt _ hn)]

/-- Convert a consecutive set of Gram columns to a signed, replicated row. -/
def gramSlice (g : Gram) (r n k m a : ℕ) : Vec :=
  ⟨project n k m a (g.mat r), Gram.bias * ones radix 243, Gram.matMask⟩

theorem slice_eval {g : Gram} (hg : g.Valid) {r a : ℕ} (hr : r < g.n)
    (size : 243 = n*k*m) (ha : a + m*n ≤ g.n) (hi : i < 243) :
    (gramSlice g r n k m a).Eval i (g.value r (a + i / (n*k) * n + i % n)) := by
  have hall (j : ℕ) (hj : j < 243) : a + j/(n*k)*n + j%n < g.n := by
    have hm : 0 < n*k := Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul] at size; omega)
    have hn : 0 < n := Nat.pos_of_mul_pos_right hm
    have hd := (Nat.div_lt_iff_lt_mul hm).mpr
      (show j < m * (n*k) by rw [mul_comm, ← size]; exact hj)
    have e := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hd)
    rw [Nat.succ_mul] at e
    have := Nat.mod_lt j hn
    omega
  have hw : 0 < radix := by decide
  have hb : Gram.bias < Lanes.base radix := by decide
  intro _
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · rw [gramSlice, get_project (size ▸ hj : j < n*k*m)]
    exact hg.matrix r hr _ (hall j hj)
  · rw [gramSlice, get_const hw hj hb]
    exact (by decide : Gram.bias ≤ Gram.matMask)
  · rw [gramSlice, get_project (size ▸ hi : i < n*k*m), get_const hw hi hb, Gram.value,
      Gram.read_eq]
    rfl

end DirectedTriangle.Census
