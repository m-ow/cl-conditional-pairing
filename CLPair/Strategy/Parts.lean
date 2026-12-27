module

public import CLPair.Strategy.OneStep

/-!
# The terms with a normal form are evaluated part by part

* `H t`: `t` reduces strictly to a term without strict steps, and the parts of that term have `H`.
* `H_of_normal`: a term with a normal form has `H`.
* `not_pair_of_snf`: the normal form of a term without strict steps that is not a pair is not one.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

open Tm (mkPair mkFst mkSnd nfb nfb_app isRedex_iff IsRedex)
open Relation (ReflTransGen)

/-- No strict step. -/
def SNf (t : Tm) : Prop := ∀ k, ¬ SStep t k

theorem normal_prj {M : Tm} (h : Normal M) (np : ∀ x y, M ≠ mkPair x y) (i : Bool) :
    Normal (.app (prj i) M) := by
  rw [normal_iff] at h ⊢
  refine Tm.nfb_app.2 ⟨by cases i <;> rfl, h, fun r => ?_⟩
  rcases Tm.isRedex_iff.1 r with e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨a, b, -, e⟩ | ⟨_, e, -⟩
  exacts [prj_ne_I e, prj_ne_app e, prj_ne_app e, np _ _ e, prj_ne_app e]

/-- Normal forms have no strict step. -/
theorem snf_of_normal {t : Tm} (h : Normal t) : SNf t := by
  intro k s
  induction s with
  | I t => exact h ⟨_, .I t⟩
  | K t u => exact h ⟨_, .K t u⟩
  | S t u v => exact h ⟨_, .S t u v⟩
  | proj i a b => cases i; exacts [h ⟨_, .fst a b⟩, h ⟨_, .snd a b⟩]
  | appL _ _ ih => exact ih h.of_appL
  | arg _ _ _ ih => exact ih h.of_appR
  | left _ _ ih => exact ih h.of_appL.of_appR
  | col hF c =>
    have hV := h.of_appL.of_appR.of_appR
    have e := h.of_appR.eq_of_conv (normal_prj hV (fun _ _ => prjW_ne_mkPair hF) true) c
    subst e
    exact h ⟨_, .spL (.refl _)⟩

theorem snf_prj {t : Tm} (h : SNf t) (np : ∀ x y, t ≠ mkPair x y) (i : Bool) :
    SNf (.app (prj i) t) := by
  intro k s
  rcases s.prj_inv with ⟨_, _, e, -⟩ | ⟨_, -, s, -⟩
  exacts [np _ _ e, h _ s]

theorem snf_prjW' {t : Tm} (h : SNf t) (np : ∀ x y, t ≠ mkPair x y) :
    ∀ u, SNf (prjW u t) ∧ ∀ x y, prjW u t ≠ mkPair x y
  | [] => ⟨h, np⟩
  | i :: u => ⟨snf_prj (snf_prjW' h np u).1 (snf_prjW' h np u).2 i,
      fun _ _ => prjW_ne_pair_of_cons⟩

/-! ### Reduction of functional terms -/

theorem red_app₁ {c a k : Tm} (hc : c = .K ∨ c = .S ∨ c = .D) (h : Red (.app c a) k) :
    ∃ a', k = .app c a' ∧ Red a a' := by
  rcases hc with rfl | rfl | rfl <;> cases h with
  | appL _ h => cases h
  | appR _ h => exact ⟨_, rfl, h⟩

theorem red_S₂ {a b k : Tm} (h : Red (.app (.app .S a) b) k) :
    ∃ a' b', k = .app (.app .S a') b' ∧ Reds a a' ∧ Reds b b' := by
  cases h with
  | appL _ h =>
    obtain ⟨a', rfl, h₂⟩ := red_app₁ (.inr (.inl rfl)) h
    exact ⟨_, _, rfl, .single h₂, .refl⟩
  | appR _ h => exact ⟨_, _, rfl, .refl, .single h⟩

theorem reds_S₂ {a b k : Tm} (h : Reds (.app (.app .S a) b) k) :
    ∃ a' b', k = .app (.app .S a') b' ∧ Reds a a' ∧ Reds b b' := by
  induction h with
  | refl => exact ⟨_, _, rfl, .refl, .refl⟩
  | tail _ h ih =>
    obtain ⟨a', b', rfl, r, s⟩ := ih
    obtain ⟨a'', b'', rfl, r', s'⟩ := red_S₂ h
    exact ⟨_, _, rfl, r.trans r', s.trans s'⟩

theorem red_fn {F k : Tm} (hF : Fn F) (h : Red F k) : Fn k := by
  cases hF with
  | I | K | S | D => cases h
  | prj i => cases i <;> cases h
  | K₁ => obtain ⟨_, rfl, -⟩ := red_app₁ (.inl rfl) h; exact .K₁ _
  | S₁ => obtain ⟨_, rfl, -⟩ := red_app₁ (.inr (.inl rfl)) h; exact .S₁ _
  | D₁ => obtain ⟨_, rfl, -⟩ := red_app₁ (.inr (.inr rfl)) h; exact .D₁ _
  | S₂ => obtain ⟨_, _, rfl, -⟩ := red_S₂ h; exact .S₂ _ _

theorem red_tower {F : Tm} (hF : Fn F) : ∀ (v : List Bool) {k : Tm}, Red (prjW v F) k →
    ∃ F', Fn F' ∧ Red F F' ∧ k = prjW v F'
  | [], k, h => ⟨k, red_fn hF h, h, rfl⟩
  | i :: v, k, h => by
    generalize e : prjW (i :: v) F = t at h
    cases h with
    | appL _ h =>
      cases e
      cases i <;> cases h
    | appR _ h =>
      cases e
      obtain ⟨F', h₁, h₂, rfl⟩ := red_tower hF v h
      exact ⟨F', h₁, h₂, rfl⟩
    | fst => exact absurd (Tm.app.inj e).2 (prjW_ne_mkPair hF)
    | snd => exact absurd (Tm.app.inj e).2 (prjW_ne_mkPair hF)
    | I => exact absurd (Tm.app.inj e).1 prj_ne_I
    | _ => exact absurd (Tm.app.inj e).1 prj_ne_app

theorem reds_tower {F : Tm} (hF : Fn F) (v : List Bool) {k : Tm} (h : Reds (prjW v F) k) :
    ∃ F', Fn F' ∧ Reds F F' ∧ k = prjW v F' := by
  induction h with
  | refl => exact ⟨F, hF, .refl, rfl⟩
  | tail _ h ih =>
    obtain ⟨F', h₁, h₂, rfl⟩ := ih
    obtain ⟨F'', h₃, h₄, e⟩ := red_tower h₁ v h
    exact ⟨F'', h₃, h₂.tail h₄, e⟩

/-- Equal towers over the same word have equal bases. -/
theorem conv_base {f f' : Tm} (hf : Fn f) (hf' : Fn f') {v : List Bool}
    (h : Conv (prjW v f) (prjW v f')) : Conv f f' := by
  obtain ⟨d, r, s⟩ := common_reduct h
  obtain ⟨g, -, r', rfl⟩ := reds_tower hf v r
  obtain ⟨g', -, s', e⟩ := reds_tower hf' v s
  cases prjW_inj e
  exact Conv.trans (reds_conv r') (reds_conv s').symm

/-! ### Terms without strict steps -/

theorem snf_or (t : Tm) : SNf t ∨ ∃ k, SStep t k := by
  by_cases h : ∃ k, SStep t k
  exacts [.inr h, .inl fun k hk => h ⟨k, hk⟩]

theorem spine_zero {t c : Tm} (h : spine t = (c, 0)) : t = c := by
  cases t with
  | app => simp [spine] at h
  | _ => exact (Prod.mk.inj h).1

theorem spine_succ {t c : Tm} {n : ℕ} (h : spine t = (c, n + 1)) :
    ∃ f a, t = .app f a ∧ spine f = (c, n) := by
  cases t with
  | app f a =>
    simp only [spine, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact ⟨f, a, rfl, Prod.ext h.1 h.2⟩
  | _ => simp [spine] at h

theorem snf_spine {P f : Tm} (hP : SNf P) (hf : Fn f) (h : Conv P f) : spine P = spine f := by
  obtain ⟨F, -, rfl, e⟩ := eq_prjW_of_snf (v := []) hP hf h
  exact e

theorem snf_cst {P c : Tm} (hP : SNf P) (hc : Atom c) (hf : Fn c) (h : Conv P c) : P = c := by
  refine spine_zero ((snf_spine hP hf h).trans ?_)
  cases c with
  | app => exact hc.elim
  | _ => rfl

theorem snf_K {P a : Tm} (hP : SNf P) (h : Conv P (.app .K a)) : ∃ a', P = .app .K a' := by
  obtain ⟨f, a', rfl, e⟩ := spine_succ (n := 0) (snf_spine hP (.K₁ a) h)
  cases spine_zero e; exact ⟨_, rfl⟩

theorem snf_D {P a : Tm} (hP : SNf P) (h : Conv P (.app .D a)) : ∃ a', P = .app .D a' := by
  obtain ⟨f, a', rfl, e⟩ := spine_succ (n := 0) (snf_spine hP (.D₁ a) h)
  cases spine_zero e; exact ⟨_, rfl⟩

theorem snf_S₂ {P a b : Tm} (hP : SNf P) (h : Conv P (.app (.app .S a) b)) :
    ∃ a' b', P = .app (.app .S a') b' := by
  obtain ⟨f, b', rfl, e⟩ := spine_succ (n := 1) (snf_spine hP (.S₂ a b) h)
  obtain ⟨f, a', rfl, e₂⟩ := spine_succ (n := 0) e
  cases spine_zero e₂; exact ⟨_, _, rfl⟩

theorem conv_D_inj {a b : Tm} (h : Conv (.app .D a) (.app .D b)) : Conv a b :=
  ((Conv.red (.fst a .I)).symm.trans ((h.appL .I).appR .D1)).trans (.red (.fst b .I))

theorem conv_K_inj {a b : Tm} (h : Conv (.app .K a) (.app .K b)) : Conv a b :=
  ((Conv.red (.K a .I)).symm.trans (h.appL .I)).trans (.red (.K b .I))

/-! ### Normal forms -/

theorem nf_app {f g : Tm} : Normal (.app f g) ↔ Normal f ∧ Normal g ∧ ¬ IsRedex f g := by
  simp only [normal_iff, nfb_app]

theorem nf_atom {c : Tm} (h : Atom c) : Normal c := by
  rintro ⟨k, hk⟩
  cases hk <;> exact h

theorem nf_D {a : Tm} (h : Normal a) : Normal (.app .D a) := by
  refine nf_app.2 ⟨nf_atom trivial, h, fun hr => ?_⟩
  rcases isRedex_iff.1 hr with e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨a, b, e | e, -⟩ | ⟨_, e, -⟩ <;> cases e

theorem reds_of_conv {t N : Tm} (hN : Normal N) (h : Conv t N) : Reds t N := by
  obtain ⟨d, r, s⟩ := common_reduct h
  cases hN.eq_of_reds s
  exact r

/-! ### Evaluation part by part -/

/-- The evaluation of `t` stops, and so do those of the parts of the result. -/
inductive H : Tm → Prop where
  | mk {t s : Tm} : St true t s → SNf s → (∀ f g, s = .app f g → H f) →
      (∀ f g, s = .app f g → H g) → H t

theorem H.back {a b : Tm} (r : St true a b) (h : H b) : H a := by
  cases h with | mk r' s h₁ h₂ => exact .mk (r.trans r') s h₁ h₂

theorem H.step {a b : Tm} (h : H a) (k : St false a b) : H b := by
  cases h with | mk r s h₁ h₂ =>
  cases r with
  | refl => exact absurd k.sstep (s _)
  | head k' r => cases k.sstep.det k'.sstep; exact .mk r s h₁ h₂

theorem H.parts {f g : Tm} (h : H (.app f g)) (s : SNf (.app f g)) : H f ∧ H g := by
  cases h with | mk r s' h₁ h₂ =>
  cases r with
  | refl => exact ⟨h₁ _ _ rfl, h₂ _ _ rfl⟩
  | head k _ => exact absurd k.sstep (s _)

theorem H.app {f g : Tm} (s : SNf (.app f g)) (hf : H f) (hg : H g) : H (.app f g) :=
  .mk (.refl _) s (fun _ _ e => (Tm.app.inj e).1 ▸ hf) fun _ _ e => (Tm.app.inj e).2 ▸ hg

theorem H.atom {c : Tm} (hc : Atom c) : H c :=
  .mk (.refl _) (fun _ => not_sstep_atom hc) (fun _ _ e => absurd e hc.ne_app)
    fun _ _ e => absurd e hc.ne_app

theorem H.stop {t : Tm} (h : H t) : ∃ s, St true t s ∧ SNf s ∧ H s := by
  cases h with | mk r s h₁ h₂ => exact ⟨_, r, s, .mk (.refl _) s h₁ h₂⟩

theorem H.prjW {t : Tm} (h : H t) (s : SNf t) (np : ∀ x y, t ≠ mkPair x y) :
    ∀ u, H (prjW u t)
  | [] => h
  | i :: u => .app (snf_prjW' s np (i :: u)).1 (.atom (atom_prj i)) (h.prjW s np u)

theorem snf_D' {a : Tm} : SNf (.app .D a) := fun _ => not_sstep_pairApp

/-- **Pairs.** -/
theorem H.pair {a b : Tm} (ha : H a) (hb : H b) : H (mkPair a b) := by
  obtain ⟨a', r, s, h⟩ := ha.stop
  refine .back (r.map (f := (mkPair · b)) (.left _)) ?_
  rcases snf_or (mkPair a' b) with k | ⟨k, hk⟩
  · exact .app k (.app snf_D' (.atom trivial) h) hb
  · generalize e : mkPair a' b = t at hk
    cases hk with
    | left _ q => cases e; exact absurd q (s _)
    | @col v F _ hF c =>
      cases e
      obtain ⟨F', hF', r', e⟩ := to_tower (v := true :: v) hF c
      have c' : Conv (CLPair.prjW v F) (CLPair.prjW v F') :=
        conv_prjW (conv_base (v := true :: v) hF hF' (c.symm.trans (SSteps.conv r'.ssteps))) v
      exact .back (St.col hF hF' r' c').one (h.parts s).2
    | appL _ q => cases e; exact absurd q (snf_D' _)
    | proj => exact absurd (Tm.app.inj e).1.symm prj_ne_app
    | arg => exact absurd (Tm.app.inj e).1.symm prj_ne_app
    | _ => cases e

/-- From the projections to the term. -/
theorem H.of_proj {t : Tm} (h : H (mkFst t)) (h' : H (mkSnd t)) : H t := by
  cases h with | mk r s h₁ h₂ =>
  generalize e : mkFst t = u at r
  generalize eb : true = b at r
  induction r generalizing t with
  | refl => subst e; exact h₂ _ _ rfl
  | head k r _ ih =>
    subst e
    generalize e : mkFst t = u at k
    cases k with
    | proj i x y =>
      cases i <;> cases e
      exact .pair (.mk r s h₁ h₂) (h'.step (.proj true x y))
    | arg i hn q =>
      cases i <;> cases e
      exact .back q.one (ih (h'.step (.arg true hn q)) s h₁ h₂ rfl rfl)
    | appL _ q => cases e; exact absurd q.sstep (not_sstep_atom trivial)
    | _ => cases e
  | _ => cases eb

theorem not_red_of_R {b : Bool} {x y : Idx.T} (h : Idx.R b x y) (e : b = false) :
    ¬ Normal x.er := by
  have := fun n => snf_of_normal (t := x.er) n
  subst e
  exact fun n => this n _ (st_of h).sstep

theorem hs_normal {x y : Idx.T} (h : Idx.Hs x y) (n : Normal x.er) : y = x := by
  rcases h.cases_head with e | ⟨_, k, _⟩
  exacts [e.symm, absurd n (not_red_of_R k.1 rfl)]

theorem hs_snf {x y : Idx.T} (h : Idx.Hs x y) (n : SNf x.er) : y = x := by
  rcases h.cases_head with e | ⟨_, k, _⟩
  exacts [e.symm, absurd (st_of k.1).sstep (n _)]

theorem conv_er {n : ℕ} {x y : Idx.T} (h : Idx.Cmp n x y) : Conv x.er y.er := h.cv

/-- A strict step of the function, under a word of projections. -/
theorem St.under {a b : Tm} (k : St false a b) (g : Tm) :
    ∀ u, St false (prjW u (.app a g)) (prjW u (.app b g))
  | [] => .appL g k
  | i :: u => .arg i (by
      cases u with
      | nil =>
        intro x y e
        rw [(Tm.app.inj e).1] at k
        exact not_sstep_pairApp k.sstep
      | cons => exact fun _ _ => prjW_ne_pair_of_cons) (St.under k g u)

/-- What compares with a normal form is evaluated part by part. If the normal form is not a pair,
so are its projections. -/
theorem Cmp_H {n : ℕ} {X N : Idx.T} (h : Idx.Cmp n X N) : Normal N.er →
    H X.er ∧ ((∀ x y, N.er ≠ mkPair x y) → ∀ u, H (prjW u X.er)) := by
  have ret : ∀ {X : Tm} {P : Prop}, (P → ∀ u, H (prjW u X)) → P →
      H X ∧ (P → ∀ u, H (prjW u X)) :=
    fun h p => ⟨h p [], h⟩
  have mv : ∀ {x y : Idx.T}, Idx.Hs x y → ∀ u, St true (prjW u x.er) (prjW u y.er) := by
    intro x y r u
    have r := st_of (r.W (u.map fun i => (none, i))).rs.r
    have e : ∀ (z : Idx.T) (u : List Bool),
        (Idx.W (u.map fun i => (none, i)) z).er = prjW u z.er := by
      intro z u
      induction u with
      | nil => rfl
      | cons i u ih => simp only [List.map, Idx.W, Idx.T.er, ih, prjW]; rfl
    rwa [e, e] at r
  induction h with
  | @«at» k X N r s =>
    intro nN
    cases hs_normal s nN
    have hk : Atom (Idx.T.c k).er := by
      cases k with
      | prj i => exact atom_prj i
      | _ => trivial
    refine ret (fun _ u => .back (mv r u) ?_) fun _ _ e => absurd e hk.ne_app
    exact (H.atom hk).prjW (fun _ => not_sstep_atom hk) (fun _ _ e => absurd e hk.ne_app) u
  | @ap _ _ p q X N P Q F G r s h₁ h₂ ih₁ ih₂ =>
    intro nN
    cases hs_normal s nN
    obtain ⟨nF, nG, nr⟩ := nf_app.1 nN
    obtain ⟨P₀, rP, sP, hP⟩ := (ih₁ nF).1.stop
    have hQ := ih₂ nG
    have cF : Conv F.er P₀ := (conv_er h₁).symm.trans (SSteps.conv rP.ssteps)
    have sF := snf_of_normal nF
    have go : ∀ u, St true (prjW u X.er) (prjW u (.app P₀ Q.er)) := fun u =>
      (mv r u).trans (St.map (f := fun t => prjW u (.app t Q.er))
        (fun k => k.under Q.er u) rP)
    by_cases eD : ∃ a, P₀ = .app .D a
    · obtain ⟨a, rfl⟩ := eD
      refine ⟨.back (go []) (.pair (hP.parts sP).2 hQ.1), fun hn => ?_⟩
      obtain ⟨a', e⟩ := snf_D sF cF
      exact absurd (congrArg (Tm.app · G.er) e) (hn _ _)
    have np : ∀ x y, Tm.app P₀ Q.er ≠ mkPair x y := fun x y e => eD ⟨x, (Tm.app.inj e).1⟩
    by_cases eP : ∃ i, P₀ = prj i
    · obtain ⟨i, rfl⟩ := eP
      have e := snf_cst sF (atom_prj i) (.prj i) cF
      have hn : ∀ x y, G.er ≠ mkPair x y := fun x y e' => nr <| isRedex_iff.2 <|
        .inr (.inr (.inr (.inl ⟨x, y, by rw [e]; cases i <;> simp [prj], e'⟩)))
      have : ∀ u, H (prjW u (.app (prj i) Q.er)) := fun u => by
        have := hQ.2 hn (u ++ [i])
        rwa [prjW_append] at this
      exact ret (P := True) (fun _ u => .back (go u) (this u)) trivial |>.imp id
        fun h _ => h trivial
    have st : SNf (.app P₀ Q.er) := by
      intro k hk
      rcases hk.app_inv with ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨i, _, _, rfl, -, -⟩ |
        ⟨_, h, -⟩ | ⟨i, _, rfl, -, -, -⟩ | ⟨u, _, rfl, -⟩ | ⟨_, _, -, rfl, -⟩
      · exact nr (isRedex_iff.2 (.inl (snf_cst (c := .I) sF trivial .I cF)))
      · exact nr (isRedex_iff.2 (.inr (.inl (snf_K sF cF))))
      · exact nr (isRedex_iff.2 (.inr (.inr (.inl (snf_S₂ sF cF)))))
      · exact eP ⟨i, rfl⟩
      · exact sP _ h
      · exact eP ⟨i, rfl⟩
      · exact eD ⟨_, rfl⟩
      · exact eD ⟨_, rfl⟩
    have : ∀ u, H (prjW u (.app P₀ Q.er)) := (H.app st hP hQ.1).prjW st np
    exact ⟨.back (go []) (this []), fun _ u => .back (go u) (this u)⟩
  | @pp _ _ _ _ _ _ X N x y z w r s _ _ ih₁ ih₂ =>
    intro nN
    cases hs_normal s nN
    exact ⟨.back (mv r []) (.pair (ih₁ nN.of_appL.of_appR).1 (ih₂ nN.of_appR).1),
      fun h => absurd rfl (h _ _)⟩
  | @pn _ _ _ _ X N x y r s _ _ ih₁ ih₂ =>
    intro nN
    have hn : ∀ x y, N.er ≠ mkPair x y := fun a b e => er_np s.np a b e
    have k₁ := ih₁ (normal_prj nN hn false)
    have k₂ := ih₂ (normal_prj nN hn true)
    have np : ∀ i : Bool, ∀ a b, Tm.app (prj i) N.er ≠ mkPair a b := fun i a b e =>
      prj_ne_app (Tm.app.inj e).1
    refine ⟨.back (mv r []) (.pair k₁.1 k₂.1), fun _ u => ?_⟩
    rcases List.eq_nil_or_concat u with rfl | ⟨u, i, rfl⟩
    · exact .back (mv r []) (.pair k₁.1 k₂.1)
    · have m := mv (r.sel (p := none) i) u
      have e : prjW (u.concat i) X.er = prjW u (Idx.T.a none (Idx.pi i) X).er := by
        rw [List.concat_eq_append, prjW_append]; rfl
      rw [e]
      refine .back m ?_
      cases i
      exacts [k₁.2 (np false) u, k₂.2 (np true) u]
  | @np _ _ _ _ X N z w r s _ _ ih₁ ih₂ =>
    intro nN
    cases hs_normal s nN
    exact ⟨.of_proj (ih₁ nN.of_appL.of_appR).1 (ih₂ nN.of_appR).1, fun h => absurd rfl (h _ _)⟩

/-- **A term with a normal form is evaluated part by part.** -/
theorem H_of_normal {t N : Tm} (h : Conv t N) (hN : Normal N) : H t := by
  obtain ⟨_, h⟩ := Idx.cm_of_conv h
  have := (Cmp_H h (by rwa [Idx.er_mk])).1
  rwa [Idx.er_mk] at this

/-! ### Normal forms that are pairs -/

theorem Cmp_not_pair {g : Tm} (sg : SNf g) (ng : ∀ x y, g ≠ mkPair x y) {n : ℕ} {X N : Idx.T}
    (h : Idx.Cmp n X N) : ∀ u, X.er = prjW u g → Normal N.er → (∀ x y, N.er ≠ mkPair x y) ∧
      ∀ i v, u = i :: v → ∃ N', N.er = .app (prj i) N' ∧ Conv N' (prjW v g) := by
  have sX : ∀ {X : Idx.T} {u}, X.er = prjW u g → SNf X.er ∧ ∀ x y, X.er ≠ mkPair x y :=
    fun e => e ▸ snf_prjW' sg ng _
  induction h with
  | @«at» k X N r s =>
    intro u e nN
    obtain ⟨sx, nx⟩ := sX e
    cases hs_normal s nN
    cases hs_snf r sx
    have hk : Atom (Idx.T.c k).er := by
      cases k with
      | prj i => exact atom_prj i
      | _ => trivial
    refine ⟨fun _ _ => hk.ne_app, ?_⟩
    rintro i v rfl
    exact absurd e hk.ne_app
  | @ap _ _ p q X N P Q F G r s h₁ h₂ =>
    intro u e nN
    obtain ⟨sx, nx⟩ := sX e
    cases hs_normal s nN
    cases hs_snf r sx
    have sP : SNf P.er := fun k hk => sx _ (.appL _ hk)
    refine ⟨fun x y e' => ?_, ?_⟩
    · have c := conv_er h₁
      rw [(Tm.app.inj e').1] at c
      obtain ⟨a, ea⟩ := snf_D sP c
      exact nx a Q.er (congrArg (Tm.app · Q.er) ea)
    · rintro i v rfl
      obtain ⟨e₁, e₂⟩ := Tm.app.inj e
      have c := conv_er h₁
      rw [e₁] at c
      have e₃ := snf_cst (snf_of_normal nN.of_appL) (atom_prj i) (.prj i) c.symm
      exact ⟨G.er, congrArg (Tm.app · G.er) e₃, e₂ ▸ (conv_er h₂).symm⟩
  | pp r =>
    intro u e nN
    obtain ⟨sx, nx⟩ := sX e
    cases hs_snf r sx
    exact absurd rfl (nx _ _)
  | pn r =>
    intro u e nN
    obtain ⟨sx, nx⟩ := sX e
    cases hs_snf r sx
    exact absurd rfl (nx _ _)
  | @np _ _ _ _ X N z w r s _ _ ih₁ ih₂ =>
    intro u e nN
    cases hs_normal s nN
    exfalso
    obtain ⟨-, k₁⟩ := ih₁ (false :: u) (congrArg (Tm.app .D1) e) nN.of_appL.of_appR
    obtain ⟨-, k₂⟩ := ih₂ (true :: u) (congrArg (Tm.app .D2) e) nN.of_appR
    obtain ⟨z', e₁, c₁⟩ := k₁ _ _ rfl
    obtain ⟨w', e₂, c₂⟩ := k₂ _ _ rfl
    have n₁ : Normal z' := (e₁ ▸ nN.of_appL.of_appR : Normal (.app (prj false) z')).of_appR
    have n₂ : Normal w' := (e₂ ▸ nN.of_appR : Normal (.app (prj true) w')).of_appR
    cases n₁.eq_of_conv n₂ (c₁.trans c₂.symm)
    exact (nf_app.1 nN).2.2
      (isRedex_iff.2 (.inr (.inr (.inr (.inr ⟨z', congrArg (Tm.app .D) e₁, e₂⟩)))))

/-- The normal form of a term without strict steps that is not a pair is not a pair. -/
theorem not_pair_of_snf {g N : Tm} (s : SNf g) (np : ∀ x y, g ≠ mkPair x y) (h : Conv g N)
    (hN : Normal N) : ∀ x y, N ≠ mkPair x y := by
  obtain ⟨_, h⟩ := Idx.cm_of_conv h
  have := (Cmp_not_pair s np h [] (Idx.er_mk _ g) (by rwa [Idx.er_mk])).1
  rwa [Idx.er_mk] at this

end Strategy

end CLPair
