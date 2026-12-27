module

public import CLPair.Strategy.Defs

/-!
# The strict step on terms

* `SStep`: the strict step. It works at the head, under a projection, and inside the first component
  of a pair; a pair `D(D1 K)d` collapses to `K` if `K` is `π_v F`, `F` functional, and `d = D2 K`.
* `St b t u`: the same step (`b = false`) and its closure (`b = true`). Here the collapse carries
  the path of its condition.
* `to_tower`: a term equal to `π_v F`, `F` functional, reduces strictly to some `π_v F'`.
* `eq_prjW_of_snf`: a term without strict steps equal to `π_v f`, `f` functional, is `π_v F`, with
  `F` functional of the same spine as `f`.
* `tower_iff`: `tower` decides the terms `π_v F`, `F` functional.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

open Tm (mkPair mkFst mkSnd)
open Relation (ReflTransGen)

/-- The strict step. -/
inductive SStep : Tm → Tm → Prop where
  | I (t : Tm) : SStep (.app .I t) t
  | K (t u : Tm) : SStep (.app (.app .K t) u) t
  | S (t u v : Tm) : SStep (.app (.app (.app .S t) u) v) (.app (.app t v) (.app u v))
  | proj (i : Bool) (a b : Tm) : SStep (.app (prj i) (mkPair a b)) (sel i a b)
  | appL {F F' : Tm} (G : Tm) : SStep F F' → SStep (.app F G) (.app F' G)
  | arg {G G' : Tm} (i : Bool) : (∀ a b, G ≠ mkPair a b) → SStep G G' →
      SStep (.app (prj i) G) (.app (prj i) G')
  | left {u u' : Tm} (v : Tm) : SStep u u' → SStep (mkPair u v) (mkPair u' v)
  | col {v : List Bool} {F d : Tm} : Fn F → Conv d (mkSnd (prjW v F)) →
      SStep (mkPair (mkFst (prjW v F)) d) (prjW v F)

/-- A strict step is in the conversion. -/
theorem SStep.conv {a b : Tm} (h : SStep a b) : Conv a b := by
  induction h with
  | I t => exact .red (.I t)
  | K t u => exact .red (.K t u)
  | S t u v => exact .red (.S t u v)
  | proj i a b => exact conv_proj i a b
  | appL G _ ih => exact ih.appL G
  | arg i _ _ ih => exact ih.appR _
  | left v _ ih => exact (ih.appR .D).appL v
  | col _ c => exact (c.appR _).trans (.sp _)

theorem SSteps.conv {a b : Tm} (h : ReflTransGen SStep a b) : Conv a b := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans (SStep.conv h)

/-! ### Terms without strict steps, and inversion -/

theorem not_sstep_atom {c k : Tm} (hc : Atom c) : ¬ SStep c k := by
  intro h
  cases h <;> exact hc

/-- Inversion of a strict step of an application. -/
theorem SStep.app_inv {F G k : Tm} (h : SStep (.app F G) k) :
    (F = .I ∧ k = G) ∨ (∃ t, F = .app .K t ∧ k = t) ∨
    (∃ t u, F = .app (.app .S t) u ∧ k = .app (.app t G) (.app u G)) ∨
    (∃ i a b, F = prj i ∧ G = mkPair a b ∧ k = sel i a b) ∨
    (∃ F', SStep F F' ∧ k = .app F' G) ∨
    (∃ i G', F = prj i ∧ (∀ a b, G ≠ mkPair a b) ∧ SStep G G' ∧ k = .app (prj i) G') ∨
    (∃ u u', F = .app .D u ∧ SStep u u' ∧ k = mkPair u' G) ∨
    ∃ v F₀, Fn F₀ ∧ F = .app .D (mkFst (prjW v F₀)) ∧ k = prjW v F₀ := by
  generalize e : Tm.app F G = t at h
  cases h with
  | I => cases e; exact .inl ⟨rfl, rfl⟩
  | K => cases e; exact .inr (.inl ⟨_, rfl, rfl⟩)
  | S => cases e; exact .inr (.inr (.inl ⟨_, _, rfl, rfl⟩))
  | proj i a b => cases e; exact .inr (.inr (.inr (.inl ⟨i, a, b, rfl, rfl, rfl⟩)))
  | appL _ h => cases e; exact .inr (.inr (.inr (.inr (.inl ⟨_, h, rfl⟩))))
  | arg i hn h₁ =>
    cases e; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i, _, rfl, hn, h₁, rfl⟩)))))
  | left _ h => cases e; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, h, rfl⟩))))))
  | col hF _ => cases e; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, hF, rfl, rfl⟩))))))

/-- A constant applied to one argument has a step only if the constant is `I` or a projection. -/
theorem not_sstep_app₁ {c a k : Tm} (hc : c = .K ∨ c = .S ∨ c = .D) : ¬ SStep (.app c a) k := by
  intro h
  have at' : Atom c := by rcases hc with rfl | rfl | rfl <;> trivial
  have np : ∀ i, c ≠ prj i := fun i e => by
    rcases hc with rfl | rfl | rfl
    exacts [prj_ne_K e.symm, prj_ne_S e.symm, prj_ne_D e.symm]
  rcases h.app_inv with ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨i, _, _, e, -⟩ | ⟨_, h, -⟩ |
    ⟨i, _, e, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, -, rfl, -⟩
  · rcases hc with e | e | e <;> cases e
  · exact at'
  · exact at'
  · exact np i e
  · exact not_sstep_atom at' h
  · exact np i e
  · exact at'
  · exact at'

/-- Functional terms have no strict step. -/
theorem not_sstep_fn {F k : Tm} (hF : Fn F) : ¬ SStep F k := by
  cases hF with
  | I | K | S | D => exact not_sstep_atom trivial
  | prj i => exact not_sstep_atom (atom_prj i)
  | K₁ => exact not_sstep_app₁ (.inl rfl)
  | S₁ => exact not_sstep_app₁ (.inr (.inl rfl))
  | D₁ => exact not_sstep_app₁ (.inr (.inr rfl))
  | S₂ a b =>
    intro h
    rcases h.app_inv with ⟨e, -⟩ | ⟨_, e, -⟩ | ⟨_, _, e, -⟩ | ⟨i, _, _, e, -⟩ | ⟨_, h, -⟩ |
      ⟨i, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, -, e, -⟩
    · cases e
    · cases e
    · cases e
    · exact prj_ne_app e.symm
    · exact not_sstep_app₁ (.inr (.inl rfl)) h
    · exact prj_ne_app e.symm
    · cases e
    · cases e

theorem not_sstep_prj {i : Bool} {k : Tm} : ¬ SStep (prj i) k := not_sstep_atom (atom_prj i)

theorem not_sstep_pairApp {a k : Tm} : ¬ SStep (.app .D a) k := not_sstep_app₁ (.inr (.inr rfl))

/-- The steps of `π_i G`. -/
theorem SStep.prj_inv {i : Bool} {G k : Tm} (h : SStep (.app (prj i) G) k) :
    (∃ a b, G = mkPair a b ∧ k = sel i a b) ∨
      ∃ G', (∀ a b, G ≠ mkPair a b) ∧ SStep G G' ∧ k = .app (prj i) G' := by
  rcases h.app_inv with ⟨e, -⟩ | ⟨_, e, -⟩ | ⟨_, _, e, -⟩ | ⟨j, a, b, e, e', rfl⟩ | ⟨_, h, -⟩ |
    ⟨j, G', e, hn, h₁, rfl⟩ | ⟨_, _, e, -⟩ | ⟨_, _, -, e, -⟩
  · exact absurd e prj_ne_I
  · exact absurd e prj_ne_app
  · exact absurd e prj_ne_app
  · cases prj_inj e; exact .inl ⟨a, b, e', rfl⟩
  · exact absurd h not_sstep_prj
  · cases prj_inj e; exact .inr ⟨G', hn, h₁, rfl⟩
  · exact absurd e prj_ne_app
  · exact absurd e prj_ne_app

/-- The steps of a pair. -/
theorem SStep.pair_inv {u v k : Tm} (h : SStep (mkPair u v) k) :
    (∃ u', SStep u u' ∧ k = mkPair u' v) ∨
      ∃ w F, Fn F ∧ u = mkFst (prjW w F) ∧ k = prjW w F := by
  rcases h.app_inv with ⟨e, -⟩ | ⟨_, e, -⟩ | ⟨_, _, e, -⟩ | ⟨i, _, _, e, -⟩ | ⟨_, h, -⟩ |
    ⟨i, _, e, -⟩ | ⟨_, u', e, h₁, rfl⟩ | ⟨w, F, hF, e, rfl⟩
  · cases e
  · cases e
  · cases e
  · exact absurd e.symm prj_ne_app
  · exact absurd h not_sstep_pairApp
  · exact absurd e.symm prj_ne_app
  · cases e; exact .inl ⟨u', h₁, rfl⟩
  · cases e; exact .inr ⟨w, F, hF, rfl, rfl⟩

/-- `π_v F`, `F` functional, has no strict step. -/
theorem not_sstep_prjW {F : Tm} (hF : Fn F) (v : List Bool) {k : Tm} : ¬ SStep (prjW v F) k := by
  induction v generalizing k with
  | nil => exact not_sstep_fn hF
  | cons i v ih =>
    intro h
    rcases SStep.prj_inv h with ⟨a, b, e, -⟩ | ⟨G', -, h, -⟩
    · exact prjW_ne_mkPair hF e
    · exact ih h

/-- **Determinism** of the strict step. -/
theorem SStep.det {t a b : Tm} (h : SStep t a) (h' : SStep t b) : a = b := by
  have key : ∀ {F G k : Tm}, Fn F → (∀ i, F ≠ prj i) → (∀ u, F ≠ .app .D u) →
      SStep (.app F G) k → (F = .I ∧ k = G) ∨ (∃ t, F = .app .K t ∧ k = t) ∨
        ∃ t u, F = .app (.app .S t) u ∧ k = .app (.app t G) (.app u G) := by
    intro F G k hF h₁ h₂ h
    rcases h.app_inv with h | h | h | ⟨i, _, _, e, -⟩ | ⟨_, h, -⟩ | ⟨i, _, e, -⟩ | ⟨_, _, e, -⟩ |
      ⟨_, _, -, e, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact absurd e (h₁ i)
    · exact absurd h (not_sstep_fn hF)
    · exact absurd e (h₁ i)
    · exact absurd e (h₂ _)
    · exact absurd e (h₂ _)
  induction h generalizing b with
  | I t =>
    rcases key .I (fun _ e => prj_ne_I e.symm) (fun _ => nofun) h' with
      ⟨-, rfl⟩ | ⟨_, e, -⟩ | ⟨_, _, e, -⟩
    · rfl
    · cases e
    · cases e
  | K t u =>
    rcases key (.K₁ t) (fun _ e => prj_ne_app e.symm) (fun _ => nofun) h' with
      ⟨e, -⟩ | ⟨_, e, rfl⟩ | ⟨_, _, e, -⟩ <;> cases e
    rfl
  | S t u v =>
    rcases key (.S₂ t u) (fun _ e => prj_ne_app e.symm) (fun _ => nofun) h' with
      ⟨e, -⟩ | ⟨_, e, -⟩ | ⟨_, _, e, rfl⟩ <;> cases e
    rfl
  | proj i =>
    rcases h'.prj_inv with ⟨_, _, e, rfl⟩ | ⟨_, hn, -⟩
    · cases e; rfl
    · exact absurd rfl (hn _ _)
  | appL G h ih =>
    rcases h'.app_inv with ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨i, _, _, rfl, -⟩ |
      ⟨_, k, rfl⟩ | ⟨i, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, -, rfl, -⟩
    · exact absurd h (not_sstep_fn .I)
    · exact absurd h (not_sstep_fn (.K₁ _))
    · exact absurd h (not_sstep_fn (.S₂ _ _))
    · exact absurd h not_sstep_prj
    · rw [ih k]
    · exact absurd h not_sstep_prj
    · exact absurd h not_sstep_pairApp
    · exact absurd h not_sstep_pairApp
  | arg i hn _ ih =>
    rcases h'.prj_inv with ⟨_, _, e, -⟩ | ⟨_, -, k, rfl⟩
    · exact absurd e (hn _ _)
    · rw [ih k]
  | left v h ih =>
    rcases h'.pair_inv with ⟨_, k, rfl⟩ | ⟨w, F, hF, rfl, -⟩
    · rw [ih k]
    · exact absurd h (not_sstep_prjW hF (false :: w))
  | @col v F _ hF _ =>
    rcases h'.pair_inv with ⟨_, h', -⟩ | ⟨w, F', _, e, rfl⟩
    · exact absurd h' (not_sstep_prjW hF (false :: v))
    · exact (Tm.app.inj e).2

/-! ### The path of the condition -/

/-- The head atom and the number of arguments. -/
def spine : Tm → Tm × ℕ
  | .app t _ => ((spine t).1, (spine t).2 + 1)
  | t => (t, 0)

theorem spine_app {t t' : Tm} (h : spine t = spine t') (u u' : Tm) :
    spine (.app t u) = spine (.app t' u') := by simp only [spine, h]

/-- The strict step (`false`) and its closure (`true`). -/
inductive St : Bool → Tm → Tm → Prop where
  | I (t : Tm) : St false (.app .I t) t
  | K (t u : Tm) : St false (.app (.app .K t) u) t
  | S (t u v : Tm) : St false (.app (.app (.app .S t) u) v) (.app (.app t v) (.app u v))
  | proj (i : Bool) (a b : Tm) : St false (.app (prj i) (mkPair a b)) (sel i a b)
  | appL {F F' : Tm} (G : Tm) : St false F F' → St false (.app F G) (.app F' G)
  | arg {G G' : Tm} (i : Bool) : (∀ a b, G ≠ mkPair a b) → St false G G' →
      St false (.app (prj i) G) (.app (prj i) G')
  | left {u u' : Tm} (v : Tm) : St false u u' → St false (mkPair u v) (mkPair u' v)
  | col {v : List Bool} {F F' d : Tm} : Fn F → Fn F' → St true d (mkSnd (prjW v F')) →
      Conv (prjW v F) (prjW v F') → St false (mkPair (mkFst (prjW v F)) d) (prjW v F)
  | refl (t : Tm) : St true t t
  | head {t u w : Tm} : St false t u → St true u w → St true t w

theorem St.both {b : Bool} {t u : Tm} (h : St b t u) :
    (b = false → SStep t u) ∧ (b = true → ReflTransGen SStep t u) := by
  induction h with
  | I => exact ⟨fun _ => .I _, nofun⟩
  | K => exact ⟨fun _ => .K _ _, nofun⟩
  | S => exact ⟨fun _ => .S _ _ _, nofun⟩
  | proj => exact ⟨fun _ => .proj _ _ _, nofun⟩
  | appL _ _ ih => exact ⟨fun _ => .appL _ (ih.1 rfl), nofun⟩
  | arg _ hn _ ih => exact ⟨fun _ => .arg _ hn (ih.1 rfl), nofun⟩
  | left _ _ ih => exact ⟨fun _ => .left _ (ih.1 rfl), nofun⟩
  | col hF _ _ c ih =>
    exact ⟨fun _ => .col hF ((SSteps.conv (ih.2 rfl)).trans (c.symm.appR _)), nofun⟩
  | refl => exact ⟨nofun, fun _ => .refl⟩
  | head _ _ ih₁ ih₂ => exact ⟨nofun, fun _ => .head (ih₁.1 rfl) (ih₂.2 rfl)⟩

theorem St.sstep {t u : Tm} (h : St false t u) : SStep t u := h.both.1 rfl
theorem St.ssteps {t u : Tm} (h : St true t u) : ReflTransGen SStep t u := h.both.2 rfl

theorem St.trans {t u w : Tm} (h : St true t u) (h' : St true u w) : St true t w := by
  generalize e : true = b at h
  induction h with
  | refl => exact h'
  | head s _ _ ih => exact .head s (ih h' rfl)
  | _ => cases e

theorem St.one {t u : Tm} (h : St false t u) : St true t u := .head h (.refl _)

theorem St.map {f : Tm → Tm} (H : ∀ {a b}, St false a b → St false (f a) (f b)) {t u : Tm}
    (h : St true t u) : St true (f t) (f u) := by
  generalize e : true = b at h
  induction h with
  | refl => exact .refl _
  | head s _ _ ih => exact .head (H s) (ih rfl)
  | _ => cases e

/-! ### From the terms with indices -/

theorem er_np {G : Idx.T} (h : Idx.NP G) : ∀ a b, G.er ≠ mkPair a b := by
  have k : ∀ {c : Idx.Con}, Atom c.tm := fun {c} => by
    cases c with
    | prj i => exact atom_prj i
    | _ => trivial
  intro a b e
  match G with
  | .c c => exact k.ne_app e
  | .a _ (.c c) _ => exact k.ne_app (Tm.app.inj e).1
  | .a _ (.a _ (.a _ _ _) _) _ => cases (Tm.app.inj (Tm.app.inj e).1).1
  | .a _ (.a _ (.c c) _) _ =>
    have e := (Tm.app.inj (Tm.app.inj e).1).1
    cases c with
    | D => exact h _ _ _ _ rfl
    | prj i => cases i <;> cases e
    | _ => cases e

theorem fn_er {F : Idx.T} (h : Idx.Fn F) : Fn F.er := by
  cases h with
  | prj i => exact .prj i
  | _ => constructor

theorem tw_er {v : List Bool} {F K : Idx.T} (h : Idx.Tw v F K) : K.er = prjW v F.er := by
  induction h with
  | nil => rfl
  | cons p i _ ih => simp only [Idx.T.er, prjW, ih]; rfl

theorem ff_er {f F : Idx.T} (h : Idx.FF f F) : spine f.er = spine F.er := by
  induction h with
  | c => rfl
  | a _ _ ih => exact spine_app ih _ _

theorem st_of {b : Bool} {x y : Idx.T} (h : Idx.R b x y) : St b x.er y.er := by
  induction h with
  | I => exact .I _
  | K => exact .K _ _
  | S => exact .S _ _ _
  | proj i x y => rw [Idx.er_sel]; exact .proj i _ _
  | appL _ _ _ ih => exact .appL _ ih
  | arg _ i n _ ih => exact .arg i (er_np n) ih
  | left _ _ _ _ ih => exact .left _ ih
  | @col v F F' K K' d _ _ _ _ k k' _ c ih =>
    have e := tw_er k
    have e' := tw_er k'
    have := St.col (v := v) (d := d.er) (fn_er k.fn) (fn_er k'.fn) (by rw [← e']; exact ih)
      (by rw [← e, ← e']; exact c)
    rw [← e] at this
    exact this
  | refl => exact .refl _
  | head _ _ ih₁ ih₂ => exact .head ih₁ ih₂

theorem tower_mk {F : Tm} (hF : Fn F) : ∀ v : List Bool,
    ∃ G, Idx.Tw v G (Idx.mk none (prjW v F)) ∧ G.er = F
  | [] => by
    refine ⟨_, .nil ?_, Idx.er_mk _ F⟩
    cases hF with
    | prj i => cases i; exacts [.prj false, .prj true]
    | _ => constructor
  | i :: v => by
    obtain ⟨G, h, e⟩ := tower_mk hF v
    refine ⟨G, ?_, e⟩
    cases i
    exacts [.cons none false h, .cons none true h]

/-- **Towers.** -/
theorem to_tower {x F : Tm} {v : List Bool} (hF : Fn F) (c : Conv x (prjW v F)) :
    ∃ F', Fn F' ∧ St true x (prjW v F') ∧ spine F' = spine F := by
  obtain ⟨G, h, e⟩ := tower_mk hF v
  obtain ⟨_, k⟩ := Idx.cm_of_conv c
  obtain ⟨f, Z, k₁, k₂, r⟩ := k.tower h []
  have r := st_of r.r
  rw [tw_er k₂] at r
  simp only [Idx.W, Idx.er_mk] at r
  exact ⟨f.er, fn_er k₂.fn, r, by rw [ff_er k₁, e]⟩

/-- A term without strict steps equal to `π_v f`, `f` functional, has the same form. -/
theorem eq_prjW_of_snf {P f : Tm} {v : List Bool} (h : ∀ k, ¬ SStep P k) (hf : Fn f)
    (c : Conv P (prjW v f)) : ∃ F, Fn F ∧ P = prjW v F ∧ spine F = spine f := by
  obtain ⟨F, hF, r, e⟩ := to_tower hf c
  refine ⟨F, hF, ?_, e⟩
  rcases r.ssteps.cases_head with e | ⟨Q, q, -⟩
  exacts [e, absurd q (h Q)]

theorem tower_prjW {F : Tm} (hF : Fn F) (v : List Bool) : tower (prjW v F) = true := by
  induction v with
  | nil =>
    cases hF with
    | prj i => cases i <;> rfl
    | _ => rfl
  | cons i v ih => cases i <;> simpa [prjW, prj, tower] using ih

theorem tower_iff {t : Tm} : tower t = true ↔ ∃ v F, Fn F ∧ t = prjW v F := by
  refine ⟨fun h => ?_, fun ⟨v, F, hF, e⟩ => e ▸ tower_prjW hF v⟩
  induction t with
  | fvar => simp [tower] at h
  | I => exact ⟨[], _, .I, rfl⟩
  | K => exact ⟨[], _, .K, rfl⟩
  | S => exact ⟨[], _, .S, rfl⟩
  | D => exact ⟨[], _, .D, rfl⟩
  | D1 => exact ⟨[], _, .prj false, rfl⟩
  | D2 => exact ⟨[], _, .prj true, rfl⟩
  | app f g _ ih =>
    cases f with
    | K => exact ⟨[], _, .K₁ g, rfl⟩
    | S => exact ⟨[], _, .S₁ g, rfl⟩
    | D => exact ⟨[], _, .D₁ g, rfl⟩
    | D1 =>
      obtain ⟨v, F, hF, rfl⟩ := ih (by simpa [tower] using h)
      exact ⟨false :: v, F, hF, rfl⟩
    | D2 =>
      obtain ⟨v, F, hF, rfl⟩ := ih (by simpa [tower] using h)
      exact ⟨true :: v, F, hF, rfl⟩
    | app a b =>
      cases a with
      | S => exact ⟨[], _, .S₂ b g, rfl⟩
      | _ => simp [tower] at h
    | _ => simp [tower] at h

end Strategy

end CLPair
