module
public import DirectedTriangle.Events
public import DirectedTriangle.Squares

/-! # Coverage of labelled prefixes

The finite checks range over every ordering of every five-position
representative. Thus every actual prefix satisfies the local conditions
in its original order, including prefixes with repeated vertices.
-/

@[expose] public section
namespace DirectedTriangle
open Census
variable {V : Type} {G : Graph V} {w z : ℕ} {v : Fin 5 → V} {y : V}

noncomputable def Graph.three (G : Graph V) (a b c : V) :=
  sig3 (G.digit a b) (G.digit a c) (G.digit b c)

def sig5 (w ax bx cx dx : ℕ) :=
  w + 4096*ax + 16384*bx + 65536*cx + 262144*dx

noncomputable def Graph.five (G : Graph V) (a b c d x : V) :=
  sig5 (Squares.fourIndex G a b c d) (G.digit a x) (G.digit b x) (G.digit c x) (G.digit d x)

def tuple5 (a b c d x : V) : Fin 5 → V :=
  fun i ↦ if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else x

namespace Census

def root5 (w : ℕ) := w % 1048576

theorem root5_eq (w : ℕ) :
    root5 w = sig5 (root4 w) (field w 6) (field w 7) (field w 8) (field w 9) := by
  norm_num [root5, sig5, root4, field, Nat.shiftRight_eq_div_pow]
  omega

theorem root5_edge {i j : Fin 5} (w : ℕ) :
    edge (root5 w) i j = edge w i j := by
  have e (i : ℕ) (hi : i < 20) : (root5 w >>> i) % 2 = (w >>> i) % 2 := by
    have h := get_trim (w := 1) hi w
    simpa [root5, Lanes.get, Lanes.base, Nat.shiftRight_eq_div_pow] using h
  unfold edge
  split
  · rename_i h
    have ha := (ends i.isLt j.isLt h.ne).1
    rw [addr, ite_eq_left h] at ha
    rw [e _ ha]
  · rename_i h
    split
    · rename_i h'
      have ha := (ends i.isLt j.isLt h'.ne').1
      rw [addr, ite_eq_right h] at ha
      rw [e _ ha]
    · rfl

theorem Matches.norm (h : Matches G v (edge w)) : Matches G v (edge (root5 w)) := by
  intro i j
  rw [root5_edge]
  exact h i j

theorem Matches.word (h : Matches G v (edge w)) :
    root5 w = G.five (v 0) (v 1) (v 2) (v 3) (v 4) := by
  rw [root5_eq, root4_eq]
  have e0 : field w 0 = G.digit (v 0) (v 1) := h.entry 0 1 (by decide)
  have e1 : field w 1 = G.digit (v 0) (v 2) := h.entry 0 2 (by decide)
  have e2 : field w 2 = G.digit (v 1) (v 2) := h.entry 1 2 (by decide)
  have e3 : field w 3 = G.digit (v 0) (v 3) := h.entry 0 3 (by decide)
  have e4 : field w 4 = G.digit (v 1) (v 3) := h.entry 1 3 (by decide)
  have e5 : field w 5 = G.digit (v 2) (v 3) := h.entry 2 3 (by decide)
  have e6 : field w 6 = G.digit (v 0) (v 4) := h.entry 0 4 (by decide)
  have e7 : field w 7 = G.digit (v 1) (v 4) := h.entry 1 4 (by decide)
  have e8 : field w 8 = G.digit (v 2) (v 4) := h.entry 2 4 (by decide)
  have e9 : field w 9 = G.digit (v 3) (v 4) := h.entry 3 4 (by decide)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  rfl

theorem Rows.prefix {r : Rows} {b : ℕ → ℕ → ℕ}
    (hc : ∀ k < level5.size, r.upperCheck b k = true) (G : Graph V) (v : Fin 5 → V) :
    ∃ w, r.check w = true ∧ Matches G v (edge w) := by
  obtain ⟨k,hk,σ,h⟩ := fives G v
  obtain ⟨t,ht⟩ := order_all.2 σ.symm
  have he := prefix_perm (v := v ∘ σ) (w := level5.get k) t (G := G) h
  rw [ht, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at he
  exact ⟨_, (Bool.and_eq_true_iff.mp (every_spec (Bool.and_eq_true_iff.mp (hc k hk)).1
    t t.isLt)).1, he⟩

theorem Rows.all_five {r : Rows} {b : ℕ → ℕ → ℕ}
    (hc : ∀ k < level5.size, r.upperCheck b k = true)
    {good : ℕ → Prop} (hl : ∀ w, r.check w = true → good (root5 w))
    (G : Graph V) (a b c d x : V) :
    good (G.five a b c d x) ∧ Matches G (tuple5 a b c d x) (edge (G.five a b c d x)) := by
  obtain ⟨w,h,hv⟩ := Rows.prefix hc G (tuple5 a b c d x)
  have e : root5 w = G.five a b c d x := hv.word
  rw [← e]
  exact ⟨hl w h, hv.norm⟩

end Census
end DirectedTriangle
