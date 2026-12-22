module
public import DirectedTriangle.Tangent

/-! # Witnessed inner sets and filters for the nested predictor -/

@[expose] public section
namespace DirectedTriangle
open Census
open scoped Classical

/-- A five-root neighborhood with proposed witness and common indices.
The regular check validates both. The density check only needs the witness index. -/
structure Inner where
  F : Family 5
  witness : Fin 5
  common : Fin 5

namespace Inner
variable (u : Inner)

def nested (E : Family 4) :=
  u.F.all fun g ↦ E.any fun s ↦ s.all fun i ↦ g.contains i.castSucc

def check (E : Family 4) (w : ℕ) :=
  u.F.witness w u.witness && u.F.common u.common && u.nested E

variable {V : Type} {G : Graph V} {a b d e x y : V} {E : Family 4}

theorem sub (h : u.nested E = true) :
    u.F.upset.inside (tuple5 a b d e x) G y → E.upset.inside (fourRoots a b d e) G y := by
  simp only [nested, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at h
  rintro ⟨g,hg,hit⟩
  obtain ⟨s,hs,he⟩ := h g hg
  refine ⟨s, hs, fun i hi ↦ ?_⟩
  have eq : fourRoots a b d e i = tuple5 a b d e x i.castSucc := by
    have ht := take_four (tuple5 a b d e x)
    exact (congrFun ht i).symm
  change G.arc (fourRoots a b d e i) y
  rw [eq]
  exact hit _ (he i hi)

theorem deficit [Fintype V] {c : Stage} {p : Law V} {w : ℕ}
    (hc : c.Context G p) (hv : Matches G (tuple5 a b d e x) (edge w))
    (h : u.check E w = true) :
    c.t - p.mass (u.F.upset.outside (tuple5 a b d e x) G) ≤
      Real.sqrt (c.α * p.holes G (E.upset.inside (fourRoots a b d e) G)) := by
  simp only [check, Bool.and_eq_true] at h
  exact hc.deficit hv h.1.1 h.1.2 (fun _ ↦ u.sub h.2)

end Inner

/-- Averaging uses independent predictors. The other three cases use
a single predictor twice, with a bound on its support probability. -/
inductive Gate
  | mean
  | plain
  | positive (i : Fin 4)
  | negative (i : Fin 4)

namespace Gate

def rho (c : Stage) : Gate → ℕ
  | .positive _ => c.degree
  | .negative _ => 10^12 - c.degree
  | _ => 10^12

def allows (c : Stage) (z : ℕ) : Gate → Bool
  | .positive i => c.regular && trit z i == 1
  | .negative i => trit z i != 1
  | _ => true

variable {V : Type}

def event (c : Stage) (G : Graph V) (v : Fin 4 → V) (x : V) : Gate → Prop
  | .positive i => c.regular = true ∧ G.arc (v i) x
  | .negative i => ¬G.arc (v i) x
  | _ => True

variable {G : Graph V} {v : Fin 4 → V} {x : V} {z : ℕ} {c : Stage}

theorem event_of (g : Gate) (hx : Family.Sees G v x z) (h : g.allows c z = true) :
    g.event c G v x := by
  cases g with
  | mean | plain => trivial
  | positive i => simpa [allows, event, (hx i).1] using h
  | negative i => simpa [allows, event, (hx i).1] using h

theorem probability [Fintype V] {p : Law V} (g : Gate) (hc : c.Context G p) (v : Fin 4 → V) :
    p.mass (fun x ↦ g.event c G v x) ≤ (g.rho c : ℝ) / 10^12 := by
  cases g with
  | mean | plain =>
    apply (p.mass_le_one _).trans
    norm_num [rho]
  | positive i =>
    by_cases h : c.regular = true
    · simpa only [event, h, true_and, rho, Stage.t] using (hc.exact_degree h (v i)).le
    · simp [event, h, Law.mass, ind, rho]
      positivity
  | negative i =>
    have h : p.mass (fun x ↦ ¬G.arc (v i) x) = 1 - p.mass (G.arc (v i)) := by
      have he (x : V) : ind (¬G.arc (v i) x) = 1 - ind (G.arc (v i) x) := by
        by_cases h : G.arc (v i) x <;> simp [ind, h]
      simp only [Law.mass, he, Law.avg_sub, Law.avg_const]
    have ht := hc.floor (v i)
    have hm : (c.degree : ℝ) ≤ (10:ℝ)^12 := by
      simpa [Stage.t, div_le_iff₀] using ht.trans (p.mass_le_one _)
    have hu : c.degree ≤ 10^12 := by exact_mod_cast hm
    simp only [event, h, rho, Nat.cast_sub hu, Nat.cast_pow, Nat.cast_ofNat]
    unfold Stage.t at ht
    linarith

end Gate
end DirectedTriangle
