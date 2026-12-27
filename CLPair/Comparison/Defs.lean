module

public import CLPair.Syntax.Basic

/-!
# Comparing two terms by their heads

* `T`: terms with an index at every application, in `ℕ` or infinite (`none`).
* `R false`: the strict step. `R true`: its reflexive and transitive closure. The collapse
  `D(D1 K)d → K` carries a strict path from `d` to `D2 K'`, with `K = K'`.
* `HS`: a strict step from a term that is not a pair.
* `Cmp n M N`: the comparison, with `n` rules for pairs.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

open Relation (ReflTransGen)

namespace Idx

/-- The atoms: variables and constants. -/
inductive Con : Type where
  | fvar : ℕ → Con
  | I : Con
  | K : Con
  | S : Con
  | D : Con
  | prj : Bool → Con

/-- The atom as a term. -/
def Con.tm : Con → Tm
  | .fvar x => .fvar x
  | .I => .I
  | .K => .K
  | .S => .S
  | .D => .D
  | .prj i => CLPair.prj i

/-- Terms with indices; `none` is infinite. -/
inductive T : Type where
  | c : Con → T
  | a : Option ℕ → T → T → T

namespace T
/-- The underlying term. -/
def er : T → Tm
  | .c k => k.tm
  | .a _ t u => .app (er t) (er u)
end T

open T

/-- A projection. -/
abbrev pi (i : Bool) : T := .c (.prj i)
/-- A pair. -/
abbrev pr (q₁ q₂ : Option ℕ) (x y : T) : T := .a q₁ (.a q₂ (.c .D) x) y

/-- Not a pair. -/
def NP (G : T) : Prop := ∀ q₁ q₂ x y, G ≠ pr q₁ q₂ x y

/-- The index goes down. -/
inductive Dn : Option ℕ → Option ℕ → Prop where
  | inf : Dn none none
  | fin (n : ℕ) : Dn (some (n + 1)) (some n)

/-- Functional terms. -/
inductive Fn : T → Prop where
  | I : Fn (.c .I)
  | K : Fn (.c .K)
  | K₁ (p) (x : T) : Fn (.a p (.c .K) x)
  | S : Fn (.c .S)
  | S₁ (p) (x : T) : Fn (.a p (.c .S) x)
  | S₂ (p q) (x y : T) : Fn (.a p (.a q (.c .S) x) y)
  | D : Fn (.c .D)
  | D₁ (p) (x : T) : Fn (.a p (.c .D) x)
  | prj (i : Bool) : Fn (pi i)

/-- `Tw v F K`: `K` is `π_v F`, with `F` functional. -/
inductive Tw : List Bool → T → T → Prop where
  | nil {F : T} : Fn F → Tw [] F F
  | cons {v : List Bool} {F K : T} (p) (i : Bool) : Tw v F K → Tw (i :: v) F (.a p (pi i) K)

/-- Conversion of the underlying terms. -/
def Cv (x y : T) : Prop := Conv x.er y.er

/-- The strict step (`false`) and its closure (`true`). -/
inductive R : Bool → T → T → Prop where
  | I {p q} (t : T) : Dn p q → R false (.a p (.c .I) t) t
  | K {p q r} (t u : T) : Dn p q → R false (.a p (.a r (.c .K) t) u) t
  | S {p q r s} (t u v : T) : Dn p q →
      R false (.a p (.a r (.a s (.c .S) t) u) v) (.a q (.a q t v) (.a q u v))
  | proj {p q₁ q₂} (i : Bool) (x y : T) : R false (.a p (pi i) (pr q₁ q₂ x y)) (if i then y else x)
  | appL {F F' : T} (p) (G : T) : R false F F' → R false (.a p F G) (.a p F' G)
  | arg {G G' : T} (p) (i : Bool) : NP G → R false G G' →
      R false (.a p (pi i) G) (.a p (pi i) G')
  | left {u u' : T} (q₁ q₂) (v : T) : R false u u' → R false (pr q₁ q₂ u v) (pr q₁ q₂ u' v)
  | col {v : List Bool} {F F' K K' d : T} {q₁ q₂ q₃ r} : Tw v F K → Tw v F' K' →
      R true d (.a r (pi true) K') → Cv K K' → R false (pr q₁ q₂ (.a q₃ (pi false) K) d) K
  | refl (t : T) : R true t t
  | head {t u v : T} : R false t u → R true u v → R true t v

/-- The head step. -/
def HS (x y : T) : Prop := R false x y ∧ NP x
/-- Head paths. -/
abbrev Hs : T → T → Prop := ReflTransGen HS
/-- Strict paths. -/
abbrev Rs : T → T → Prop := ReflTransGen (R false)

/-- The head path does not reach a pair. -/
def NoP (N : T) : Prop := ∀ q₁ q₂ x y, ¬ Hs N (pr q₁ q₂ x y)

/-- A projection, with infinite index. -/
abbrev pj (i : Bool) (x : T) : T := .a none (pi i) x

/-- **The comparison.** -/
inductive Cmp : ℕ → T → T → Prop where
  | at {k : Con} {M N : T} : Hs M (.c k) → Hs N (.c k) → Cmp 0 M N
  | ap {m n p q} {M N P Q F G : T} : Hs M (.a p P Q) → Hs N (.a q F G) →
      Cmp m P F → Cmp n Q G → Cmp (m + n) M N
  | pp {m n p₁ p₂ q₁ q₂} {M N x y z w : T} : Hs M (pr p₁ p₂ x y) → Hs N (pr q₁ q₂ z w) →
      Cmp m x z → Cmp n y w → Cmp (m + n + 1) M N
  | pn {m n p₁ p₂} {M N x y : T} : Hs M (pr p₁ p₂ x y) → NoP N →
      Cmp m x (pj false N) → Cmp n y (pj true N) → Cmp (m + n + 1) M N
  | np {m n q₁ q₂} {M N z w : T} : NoP M → Hs N (pr q₁ q₂ z w) →
      Cmp m (pj false M) z → Cmp n (pj true M) w → Cmp (m + n + 1) M N

/-- The comparison, without the cost. -/
def Cm (M N : T) : Prop := ∃ n, Cmp n M N

end Idx

end CLPair
