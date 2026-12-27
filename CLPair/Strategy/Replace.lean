module

public import CLPair.Strategy.Parts

/-!
# Replacing subterms by their normal forms

* `Ch t t'`: `t'` is `t` with some disjoint subterms replaced by their normal forms.
* `Ch.step_back`, `Ch.snf`: a term without strict steps has none after the replacement.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

open Tm (mkPair mkFst mkSnd nfb nfb_app isRedex_iff IsRedex)
open Relation (ReflTransGen)

/-! ### Replacing subterms by their normal forms -/

/-- `t'` is `t` with some disjoint subterms replaced by their normal forms. -/
inductive Ch : Tm → Tm → Prop where
  | atom {c : Tm} : Atom c → Ch c c
  | app {f f' g g' : Tm} : Ch f f' → Ch g g' → Ch (.app f g) (.app f' g')
  | nf {t N : Tm} : Conv t N → Normal N → Ch t N

theorem Ch.refl : ∀ t : Tm, Ch t t
  | .app f g => .app (Ch.refl f) (Ch.refl g)
  | .fvar _ => .atom trivial
  | .I => .atom trivial
  | .K => .atom trivial
  | .S => .atom trivial
  | .D => .atom trivial
  | .D1 => .atom trivial
  | .D2 => .atom trivial

theorem Ch.conv {t t' : Tm} (h : Ch t t') : Conv t t' := by
  induction h with
  | atom => exact .refl _
  | app _ _ ih₁ ih₂ => exact conv_app ih₁ ih₂
  | nf h _ => exact h

theorem Ch.of_atom {c t : Tm} (h : Ch c t) (hc : Atom c) : t = c := by
  cases h with
  | atom => rfl
  | app => exact hc.elim
  | nf h hN => exact hN.eq_of_conv (nf_atom hc) h.symm

theorem Ch.of_K {a t : Tm} (h : Ch (.app .K a) t) : ∃ a', t = .app .K a' ∧ Ch a a' := by
  cases h with
  | atom h => exact h.elim
  | app h h' => cases h.of_atom trivial; exact ⟨_, rfl, h'⟩
  | nf h hN =>
    obtain ⟨a', rfl⟩ := snf_K (snf_of_normal hN) h.symm
    exact ⟨a', rfl, .nf (conv_K_inj h) hN.of_appR⟩

theorem Ch.of_D {a t : Tm} (h : Ch (.app .D a) t) : ∃ a', t = .app .D a' ∧ Ch a a' := by
  cases h with
  | atom h => exact h.elim
  | app h h' => cases h.of_atom trivial; exact ⟨_, rfl, h'⟩
  | nf h hN =>
    obtain ⟨a', rfl⟩ := snf_D (snf_of_normal hN) h.symm
    exact ⟨a', rfl, .nf (conv_D_inj h) hN.of_appR⟩

theorem reds_S₁ {a k : Tm} (h : Reds (.app .S a) k) : ∃ a', k = .app .S a' ∧ Reds a a' := by
  induction h with
  | refl => exact ⟨_, rfl, .refl⟩
  | tail _ h ih =>
    obtain ⟨a', rfl, r⟩ := ih
    obtain ⟨a'', rfl, h₂⟩ := red_app₁ (.inr (.inl rfl)) h
    exact ⟨a'', rfl, r.tail h₂⟩

theorem Ch.of_S₂ {a b t : Tm} (h : Ch (.app (.app .S a) b) t) :
    ∃ a' b', t = .app (.app .S a') b' ∧ Ch a a' ∧ Ch b b' := by
  cases h with
  | atom h => exact h.elim
  | nf h hN =>
    obtain ⟨a', b', rfl, r, s⟩ := reds_S₂ (reds_of_conv hN h)
    exact ⟨a', b', rfl, .nf (reds_conv r) hN.of_appL.of_appR, .nf (reds_conv s) hN.of_appR⟩
  | app h h' =>
    cases h with
    | atom h => exact h.elim
    | app h h'' => cases h.of_atom trivial; exact ⟨_, _, rfl, h'', h'⟩
    | nf h hN =>
      obtain ⟨a', rfl, r⟩ := reds_S₁ (reds_of_conv hN h)
      exact ⟨_, _, rfl, .nf (reds_conv r) hN.of_appR, h'⟩

theorem Ch.of_pair {a b t : Tm} (h : Ch (mkPair a b) t) :
    (∃ a' b', t = mkPair a' b' ∧ Ch a a' ∧ Ch b b') ∨
      (Normal t ∧ Conv (mkPair a b) t ∧ ∀ x y, t ≠ mkPair x y) := by
  cases h with
  | atom h => exact h.elim
  | app h h' => obtain ⟨a', rfl, k⟩ := h.of_D; exact .inl ⟨_, _, rfl, k, h'⟩
  | nf h hN =>
    by_cases e : ∃ x y, t = mkPair x y
    · obtain ⟨x, y, rfl⟩ := e
      have k : ∀ i, Conv (sel i a b) (sel i x y) := fun i =>
        ((conv_proj i a b).symm.trans (h.appR _)).trans (conv_proj i x y)
      exact .inl ⟨x, y, rfl, .nf (k false) hN.of_appL.of_appR, .nf (k true) hN.of_appR⟩
    · exact .inr ⟨hN, h, fun x y k => e ⟨x, y, k⟩⟩

/-- A step after the replacement gives a step before. -/
theorem Ch.step_back {t' k : Tm} (h : SStep t' k) : ∀ {t : Tm}, Ch t t' → ∃ k', SStep t k' := by
  have split : ∀ {t f g : Tm}, (∃ k, SStep (.app f g) k) → Ch t (.app f g) →
      ∃ F G, t = .app F G ∧ Ch F f ∧ Ch G g ∧ ((∃ k', SStep t k') ∨ SNf F) := by
    rintro t f g ⟨k, hk⟩ h
    cases h with
    | atom h => exact h.elim
    | nf _ hN => exact absurd hk (snf_of_normal hN _)
    | @app F _ G _ h h' =>
      refine ⟨F, G, rfl, h, h', ?_⟩
      rcases snf_or F with s | ⟨k, s⟩
      exacts [.inr s, .inl ⟨_, .appL _ s⟩]
  induction h with
  | I t =>
    intro t₀ c
    obtain ⟨F, G, rfl, h, -, k | hF⟩ := split ⟨_, .I _⟩ c
    · exact k
    · cases snf_cst (c := .I) hF trivial .I h.conv; exact ⟨_, .I _⟩
  | K t u =>
    intro t₀ c
    obtain ⟨F, G, rfl, h, -, k | hF⟩ := split ⟨_, .K _ _⟩ c
    · exact k
    · obtain ⟨_, rfl⟩ := snf_K hF h.conv; exact ⟨_, .K _ _⟩
  | S t u v =>
    intro t₀ c
    obtain ⟨F, G, rfl, h, -, k | hF⟩ := split ⟨_, .S _ _ _⟩ c
    · exact k
    · obtain ⟨_, _, rfl⟩ := snf_S₂ hF h.conv; exact ⟨_, .S _ _ _⟩
  | proj i a b =>
    intro t₀ c
    obtain ⟨F, G, rfl, h, h', k | hF⟩ := split ⟨_, .proj i a b⟩ c
    · exact k
    · cases snf_cst hF (atom_prj i) (.prj i) h.conv
      by_cases e : ∃ x y, G = mkPair x y
      · obtain ⟨x, y, rfl⟩ := e; exact ⟨_, .proj i _ _⟩
      have hn : ∀ x y, G ≠ mkPair x y := fun x y k => e ⟨x, y, k⟩
      rcases snf_or G with s | ⟨k, s⟩
      · exfalso
        cases h' with
        | atom h => exact h.elim
        | nf h hN => exact not_pair_of_snf s hn h hN _ _ rfl
        | app h _ =>
          obtain ⟨_, rfl⟩ := snf_D (fun k hk => s _ (.appL _ hk)) h.conv
          exact hn _ _ rfl
      · exact ⟨_, .arg i hn s⟩
  | appL g hs ih =>
    intro t₀ c
    obtain ⟨F, G, rfl, h, -, -⟩ := split ⟨_, .appL g hs⟩ c
    obtain ⟨k, hk⟩ := ih h
    exact ⟨_, .appL _ hk⟩
  | arg i hn hs ih =>
    intro t₀ c
    obtain ⟨F, G, rfl, h, h', k | hF⟩ := split ⟨_, .arg i hn hs⟩ c
    · exact k
    · cases snf_cst hF (atom_prj i) (.prj i) h.conv
      by_cases e : ∃ x y, G = mkPair x y
      · obtain ⟨x, y, rfl⟩ := e; exact ⟨_, .proj i _ _⟩
      · obtain ⟨k, hk⟩ := ih h'
        exact ⟨_, .arg i (fun x y k => e ⟨x, y, k⟩) hk⟩
  | left v hs ih =>
    intro t₀ c
    obtain ⟨F, G, rfl, h, h', k | hF⟩ := split ⟨_, .left v hs⟩ c
    · exact k
    · obtain ⟨a, rfl⟩ := snf_D hF h.conv
      obtain ⟨_, e, h⟩ := h.of_D
      cases e
      obtain ⟨k, hk⟩ := ih h
      exact ⟨_, .left _ hk⟩
  | @col v f d hf hc =>
    intro t₀ c
    obtain ⟨F, G, rfl, h, h', k | hF⟩ := split ⟨_, .col hf hc⟩ c
    · exact k
    · obtain ⟨a, rfl⟩ := snf_D hF h.conv
      have ca := conv_D_inj h.conv
      rcases snf_or a with s | ⟨k, s⟩
      · obtain ⟨F₀, h₀, rfl, -⟩ := eq_prjW_of_snf (v := false :: v) s hf ca
        have cV := conv_prjW (conv_base (v := false :: v) hf h₀ ca.symm) (true :: v)
        exact ⟨_, .col h₀ ((h'.conv.trans hc).trans cV)⟩
      · exact ⟨_, .left _ s⟩

theorem Ch.snf {t t' : Tm} (h : Ch t t') (s : SNf t) : SNf t' := fun _ k =>
  let ⟨_, k'⟩ := h.step_back k
  s _ k'

theorem Ch.tower {v : List Bool} {F t : Tm} (hF : Fn F) (h : Ch (prjW v F) t) :
    ∃ F', Fn F' ∧ t = prjW v F' := by
  obtain ⟨F', h', e, -⟩ := eq_prjW_of_snf (h.snf fun _ => not_sstep_prjW hF v) hF h.conv.symm
  exact ⟨F', h', e⟩

/-! ### Strict steps after the replacement -/

theorem Ch.nf_step {t k N : Tm} (h : Conv t N) (hN : Normal N) (s : SStep t k) : Ch k N :=
  .nf (s.conv.symm.trans h) hN

theorem Ch.D_step {g k p : Tm} (h : Ch g (.app .D p)) (s : SStep g k) : Ch k (.app .D p) := by
  cases h with
  | atom h => exact h.elim
  | nf h hN => exact .nf_step h hN s
  | app h h' =>
    rename_i x y
    rcases snf_or x with q | ⟨x₁, q⟩
    · cases snf_cst (c := .D) q trivial .D h.conv
      exact absurd s not_sstep_pairApp
    · cases s.det (.appL y q)
      exact .app (.nf_step h.conv (nf_atom trivial) q) h'

/-- A term that is not a pair, replaced by a pair: its strict step is inside a replaced term. -/
theorem Ch.pair_step {g k p q : Tm} (h : Ch g (mkPair p q)) (hn : ∀ x y, g ≠ mkPair x y)
    (s : SStep g k) : Ch k (mkPair p q) := by
  cases h with
  | atom h => exact h.elim
  | nf h hN => exact .nf_step h hN s
  | app h h' =>
    rename_i x y
    rcases snf_or x with r | ⟨x₁, r⟩
    · obtain ⟨a, rfl⟩ := snf_D r h.conv
      exact absurd rfl (hn _ _)
    · cases s.det (.appL y r)
      exact .app (h.D_step r) h'

end Strategy

end CLPair
