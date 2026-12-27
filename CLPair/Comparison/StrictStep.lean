module

public import CLPair.Comparison.Defs

/-!
# The strict step

`Tw.stuck`: the terms `π_v F`, `F` functional, have no strict step. `R.det`: a term has at most one.
`Rs.of_proj`: from the projections of a term to the term.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

open Relation (ReflTransGen)

namespace Idx

open T

theorem Rs.r {x y : T} (h : Rs x y) : R true x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | head h _ ih => exact .head h ih

/-! ### Towers do not move -/

theorem not_c {k : Con} {y : T} : ¬ R false (.c k) y := nofun

theorem not_fn {F y : T} (h : Fn F) : ¬ R false F y := by
  intro s
  cases h with
  | K₁ | S₁ | D₁ => cases s with | appL _ _ h => exact not_c h
  | S₂ => cases s with | appL _ _ h => cases h with | appL _ _ h => exact not_c h
  | _ => exact not_c s

theorem not_Dapp {p} {x y : T} : ¬ R false (.a p (.c .D) x) y := not_fn (.D₁ p x)

theorem Tw.np {v : List Bool} {F K : T} (h : Tw v F K) : NP K := by
  intro q₁ q₂ x y e
  cases h with
  | nil h => subst e; cases h
  | cons => cases e

theorem Tw.stuck {v : List Bool} {F K y : T} (h : Tw v F K) : ¬ R false K y := by
  induction h generalizing y with
  | nil h => exact not_fn h
  | cons p i h ih =>
    intro s
    cases s with
    | proj => exact h.np _ _ _ _ rfl
    | appL _ _ h => exact not_c h
    | arg _ _ _ h => exact ih h

/-- **Determinism.** -/
theorem R.det' {b : Bool} {x y z : T} (h : R b x y) : b = false → R false x z → y = z := by
  induction h generalizing z with
  | I t _ => intro _ s; cases s with
    | I => rfl
    | appL _ _ h => exact absurd h not_c
  | K t u _ => intro _ s; cases s with
    | K => rfl
    | appL _ _ h => exact absurd h (not_fn (.K₁ _ _))
  | S t u v d => intro _ s; cases s with
    | S _ _ _ d' => cases d <;> cases d' <;> rfl
    | appL _ _ h => exact absurd h (not_fn (.S₂ _ _ _ _))
  | proj i x y => intro _ s; cases s with
    | proj => rfl
    | appL _ _ h => exact absurd h not_c
    | arg _ _ hn => exact absurd rfl (hn _ _ _ _)
  | appL p G h ih => intro _ s; cases s with
    | I => exact absurd h not_c
    | K => exact absurd h (not_fn (.K₁ _ _))
    | S => exact absurd h (not_fn (.S₂ _ _ _ _))
    | proj => exact absurd h not_c
    | appL _ _ h' => rw [ih rfl h']
    | arg => exact absurd h not_c
    | left => exact absurd h not_Dapp
    | col => exact absurd h not_Dapp
  | arg p i hn h ih => intro _ s; cases s with
    | proj => exact absurd rfl (hn _ _ _ _)
    | appL _ _ h' => exact absurd h' not_c
    | arg _ _ _ h' => rw [ih rfl h']
  | left q₁ q₂ v h ih => intro _ s; cases s with
    | appL _ _ h' => exact absurd h' not_Dapp
    | left _ _ _ h' => rw [ih rfl h']
    | col k => exact absurd h (Tw.stuck (.cons _ _ k))
  | col k => intro _ s; cases s with
    | appL _ _ h' => exact absurd h' not_Dapp
    | left _ _ _ h' => exact absurd h' (Tw.stuck (.cons _ _ k))
    | col => rfl
  | refl => exact nofun
  | head => exact nofun

theorem R.det {x y z : T} (h : R false x y) (h' : R false x z) : y = z := h.det' rfl h'
theorem HS.det {x y z : T} (h : HS x y) (h' : HS x z) : y = z := h.1.det h'.1

/-- Of two points of a path, one comes first. -/
theorem Hs.cmp {x y z : T} (h : Hs x y) (h' : Hs x z) : Hs y z ∨ Hs z y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .inl h'
  | head h r ih =>
    rcases h'.cases_head with rfl | ⟨w, k, r'⟩
    · exact .inr (.head h r)
    · cases h.det k; exact ih r'

theorem Hs.pair {q₁ q₂} {x y z : T} (h : Hs (pr q₁ q₂ x y) z) : z = pr q₁ q₂ x y := by
  rcases h.cases_head with e | ⟨_, k, _⟩
  · exact e.symm
  · exact absurd rfl (k.2 _ _ _ _)

theorem Hs.to_pair {q₁ q₂} {x y z w : T} (h : Hs x (pr q₁ q₂ y z)) (h' : Hs x w) :
    Hs w (pr q₁ q₂ y z) := by
  rcases h.cmp h' with k | k
  · rw [k.pair]
  · exact k

theorem NoP.fwd {x y : T} (h : NoP x) (r : Hs x y) : NoP y := fun _ _ _ _ k => h _ _ _ _ (r.trans k)
theorem NoP.np {x : T} (h : NoP x) : NP x := by
  rintro _ _ _ _ rfl; exact h _ _ _ _ .refl

theorem Rs.stuck {x y : T} (h : Rs x y) (s : ∀ z, ¬ R false x z) : y = x := by
  rcases h.cases_head with e | ⟨_, k, _⟩
  exacts [e.symm, absurd k (s _)]

/-- A path to a stuck term goes through every step. -/
theorem Rs.after {x y z : T} (h : Rs x z) (s : ∀ w, ¬ R false z w) (k : R false x y) : Rs y z := by
  rcases h.cases_head with rfl | ⟨_, k', r⟩
  · exact absurd k (s _)
  · cases k.det k'; exact r

/-! ### Contexts -/

theorem np_app {p} {F G : T} (h : ∀ q x, F ≠ .a q (.c .D) x) : NP (.a p F G) := by
  intro _ _ _ _ e; cases e; exact h _ _ rfl

theorem np_pi {p} {i : Bool} {G : T} : NP (.a p (pi i) G) := np_app nofun

theorem Hs.rs {x y : T} (h : Hs x y) : Rs x y := h.lift id fun _ _ h => h.1

theorem Rs.app {F F' : T} (p) (G : T) (h : Rs F F') : Hs (.a p F G) (.a p F' G) :=
  h.lift (T.a p · G) fun _ _ h => ⟨.appL _ _ h, np_app (by rintro q x rfl; exact not_Dapp h)⟩

theorem HS.pi {x y : T} (p) (i : Bool) (h : HS x y) : HS (.a p (pi i) x) (.a p (pi i) y) :=
  ⟨.arg _ _ h.2 h.1, np_pi⟩

theorem Hs.pi {x y : T} (p) (i : Bool) (h : Hs x y) : Hs (.a p (pi i) x) (.a p (pi i) y) :=
  h.lift _ fun _ _ h => h.pi p i

theorem Hs.sel {p q₁ q₂} {x y z : T} (i : Bool) (h : Hs x (pr q₁ q₂ y z)) :
    Hs (.a p (Idx.pi i) x) (if i then z else y) := (h.pi p i).tail ⟨.proj _ _ _, np_pi⟩

theorem Rs.left {x y : T} (q₁ q₂) (v : T) (h : Rs x y) : Rs (pr q₁ q₂ x v) (pr q₁ q₂ y v) :=
  h.lift (pr q₁ q₂ · v) fun _ _ h => .left _ _ _ h

/-- Under a projection, a term that does not reach a pair moves by the head. -/
theorem NoP.path {x y : T} {p} {i : Bool} (h : NoP x) (r : Rs (.a p (pi i) x) y) :
    ∃ x', y = .a p (pi i) x' ∧ Hs x x' := by
  induction r with
  | refl => exact ⟨x, rfl, .refl⟩
  | tail _ k ih =>
    obtain ⟨x', rfl, r⟩ := ih
    cases k with
    | proj => exact absurd r (h _ _ _ _)
    | appL _ _ k => exact absurd k not_c
    | arg _ _ hn k => exact ⟨_, rfl, r.tail ⟨k, hn⟩⟩

theorem NoP.pi {x : T} {p} {i : Bool} (h : NoP x) : NoP (.a p (Idx.pi i) x) := by
  intro _ _ _ _ r
  obtain ⟨_, e, _⟩ := h.path r.rs
  cases e

/-! ### Conversion and reduction -/

theorem er_sel (i : Bool) (x y : T) : (if i then y else x).er = sel i x.er y.er := by
  cases i <;> rfl

theorem R.red {b : Bool} {x y : T} (h : R b x y) : Reds x.er y.er := by
  induction h with
  | I => exact .single (.I _)
  | K => exact .single (.K _ _)
  | S => exact .single (.S _ _ _)
  | proj i => cases i; exacts [.single (.fst _ _), .single (.snd _ _)]
  | appL _ _ _ ih => exact reds_appL _ ih
  | arg _ _ _ _ ih => exact reds_appR _ ih
  | left _ _ _ _ ih => exact reds_pair ih .refl
  | col _ _ _ c ih => exact (reds_pair .refl ih).tail (.spL (Conv.symm c.symm))
  | refl => exact .refl
  | head _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Rs.red {x y : T} (h : Rs x y) : Reds x.er y.er := h.r.red
theorem Rs.cv {x y : T} (h : Rs x y) : Cv x y := reds_conv h.red

theorem Cv.symm {x y : T} (h : Cv x y) : Cv y x := Conv.symm h
theorem Cv.trans {x y z : T} (h : Cv x y) (h' : Cv y z) : Cv x z := Conv.trans h h'

/-- **From the two projections to the term.** -/
theorem Rs.of_proj {v : List Bool} {F F' K K' x : T} {p q r r'} (k : Tw v F K) (k' : Tw v F' K')
    (h : Rs (.a p (pi false) x) (.a r (pi false) K))
    (h' : Rs (.a q (pi true) x) (.a r' (pi true) K')) (c : Cv x K) (c' : Cv x K') : Rs x K := by
  generalize e : T.a p (pi false) x = X at h
  induction h using ReflTransGen.head_induction_on generalizing x with
  | refl => cases e; exact .refl
  | head s t ih =>
    subst e
    have st : ∀ w, ¬ R false (.a r' (pi true) K') w := fun _ => Tw.stuck (.cons _ _ k')
    cases s with
    | proj =>
      exact (Rs.left _ _ _ t).tail (.col k k' (h'.after st (.proj true _ _)).r (c.symm.trans c'))
    | appL _ _ s => exact absurd s not_c
    | arg _ _ hn s =>
      have cs := (Rs.cv (.single s)).symm
      exact .head s (ih (h'.after st (.arg _ _ hn s)) (cs.trans c) (cs.trans c') rfl)

end Idx

end CLPair
