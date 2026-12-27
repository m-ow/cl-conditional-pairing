module

public import CLPair.Strategy.Replace

/-!
# The strategy on the terms without strict steps

* `one_snf`, `snf_one`: on a term without strict steps, the strategy works in the function or in
  the argument, or makes a last collapse; the result has no strict step.
* `orbit_app`: such an orbit reaches a normal form if those of the function and the argument do.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

open Tm (mkPair mkFst mkSnd nfb nfb_app isRedex_iff)

variable {C : Tm → Tm → Bool}

/-- The strict steps of a pair, with the condition of the collapse. -/
theorem sstep_pair_inv {a b k : Tm} (h : SStep (mkPair a b) k) :
    (∃ a', SStep a a') ∨
      ∃ v F, Fn F ∧ a = mkFst (prjW v F) ∧ Conv b (mkSnd (prjW v F)) := by
  generalize e : mkPair a b = t at h
  cases h with
  | left _ h => cases e; exact .inl ⟨_, h⟩
  | col hF c => cases e; exact .inr ⟨_, _, hF, rfl, c⟩
  | appL _ h => cases e; exact absurd h not_sstep_pairApp
  | proj i => exact absurd (Tm.app.inj e).1.symm prj_ne_app
  | arg i => exact absurd (Tm.app.inj e).1.symm prj_ne_app
  | _ => cases e

theorem nfb_false {t : Tm} (h : ¬ Normal t) : nfb t = false := by
  simpa using mt normal_iff.2 h

/-! ### The equations of the evaluation -/

theorem hd_K (a : Tm) : hd C (.app .K a) = none := by
  rw [hd_app (f := .K) _ fun _ => nofun]; simp [rt, hd_atom (c := .K) trivial]

theorem hd_S (a : Tm) : hd C (.app .S a) = none := by
  rw [hd_app (f := .S) _ fun _ => nofun]; simp [rt, hd_atom (c := .S) trivial]

theorem hd_S₂ (a b : Tm) : hd C (.app (.app .S a) b) = none := by
  rw [hd_app (f := .app .S a) _ fun _ => nofun]; simp [rt, hd_S]

theorem hd_D (a : Tm) : hd C (.app .D a) = none := by
  rw [hd_app (f := .D) _ fun _ => nofun]; simp [rt, hd_atom (c := .D) trivial]

theorem hd_fn {F : Tm} (h : Fn F) : hd C F = none := by
  cases h with
  | I | K | S | D => exact hd_atom trivial
  | prj i => exact hd_atom (atom_prj i)
  | K₁ => exact hd_K _
  | S₁ => exact hd_S _
  | D₁ => exact hd_D _
  | S₂ => exact hd_S₂ _ _

theorem rt_none {f g : Tm} (hf : ¬ Fn f) : rt (.app f g) = none := by
  cases h : rt (.app f g) with
  | none => rfl
  | some r =>
    exfalso
    unfold rt at h
    split at h
    · rename_i e; cases e; exact hf .I
    · rename_i e; cases e; exact hf (.K₁ _)
    · rename_i e; cases e; exact hf (.S₂ _ _)
    · rename_i e; cases e; exact hf (.prj false)
    · rename_i e; cases e; exact hf (.prj true)
    · cases h

theorem rt_prj {i : Bool} {g : Tm} (hn : ∀ x y, g ≠ mkPair x y) :
    rt (.app (prj i) g) = none := by
  cases h : rt (.app (prj i) g) with
  | none => rfl
  | some r =>
    exfalso
    unfold rt at h
    split at h
    · rename_i e; exact prj_ne_I (Tm.app.inj e).1
    · rename_i e; exact prj_ne_app (Tm.app.inj e).1
    · rename_i e; exact prj_ne_app (Tm.app.inj e).1
    · rename_i e; exact hn _ _ (Tm.app.inj e).2
    · rename_i e; exact hn _ _ (Tm.app.inj e).2
    · cases h

theorem hd_appL {f f' : Tm} (g : Tm) (h : hd C f = some f') :
    hd C (.app f g) = some (.app f' g) := by
  have hf : ¬ Fn f := fun k => by rw [hd_fn k] at h; cases h
  rw [hd_app (f := f) _ fun a e => hf (e ▸ .D₁ a), rt_none hf]
  have : ¬ (f = .D1 ∨ f = .D2) := by
    rintro (rfl | rfl)
    exacts [hf (.prj false), hf (.prj true)]
  simp [this, h]

theorem hd_prj (i : Bool) {g : Tm} (hn : ∀ x y, g ≠ mkPair x y) :
    hd C (.app (prj i) g) = (hd C g).map (.app (prj i) ·) := by
  rw [hd_app _ fun a e => prj_ne_app e, rt_prj hn]
  cases i <;> simp [prj]

theorem hd_left {a a' : Tm} (b : Tm) (h : hd C a = some a') :
    hd C (mkPair a b) = some (mkPair a' b) := by rw [hd_pair, h]

theorem not_normal_of_hd (hC : Sound C) {t r : Tm} (h : hd C t = some r) : ¬ Normal t :=
  fun hN => hN ⟨r, ((hd_one_nstep hC _ t le_rfl).1 r h).red⟩

theorem one_of_hd (hC : Sound C) {t r : Tm} (h : hd C t = some r) : one C t = r := by
  have ha : ¬ Atom t := fun k => by rw [hd_atom k] at h; cases h
  cases t with
  | app f g => rw [one_app, nfb_false (not_normal_of_hd hC h), h]; rfl
  | _ => exact absurd trivial ha

/-! ### The strategy under one symbol -/

theorem one_D (a : Tm) : one C (.app .D a) = .app .D (one C a) := by
  by_cases h : Normal a
  · rw [one_normal (nf_D h), one_normal h]
  · have h' : nfb (.app .D a) = false := nfb_false fun k => h k.of_appR
    rw [one_app, h', hd_D]
    simp [nfb, nfb_false h]

theorem one_prj (hC : Sound C) (i : Bool) {g : Tm} (hn : ∀ x y, g ≠ mkPair x y) :
    one C (.app (prj i) g) = .app (prj i) (one C g) := by
  by_cases h : Normal g
  · rw [one_normal (normal_prj h hn i), one_normal h]
  cases e : hd C g with
  | some r =>
    rw [one_of_hd hC e]
    exact one_of_hd hC (by rw [hd_prj i hn, e]; rfl)
  | none =>
    have h' : nfb (.app (prj i) g) = false := nfb_false fun k => h k.of_appR
    have hp : nfb (prj i) = true := by cases i <;> rfl
    rw [one_app, h', hd_prj i hn, e]
    simp [hp, nfb_false h]

/-! ### Terms without strict steps -/

theorem rt_sstep {t r : Tm} (h : rt t = some r) : SStep t r := by
  unfold rt at h
  split at h
  · cases h; exact .I _
  · cases h; exact .K _ _
  · cases h; exact .S _ _ _
  · cases h; exact .proj false _ _
  · cases h; exact .proj true _ _
  · cases h

/-- **The strategy on a term without strict steps.** -/
theorem one_snf (hC : Sound C) {f g : Tm} (s : SNf (.app f g)) (hN : ¬ Normal (.app f g)) :
    (¬ Normal f ∧ one C (.app f g) = .app (one C f) g) ∨
    (¬ Normal g ∧ one C (.app f g) = .app f (one C g)) ∨
    ∃ X, f = .app .D (mkFst X) ∧ g = mkSnd X ∧ Normal X ∧ one C (.app f g) = X := by
  cases h : hd C (.app f g) with
  | none =>
    by_cases hf : Normal f
    · by_cases hg : Normal g
      · refine .inr (.inr ?_)
        have hr : Tm.IsRedex f g := by
          by_contra hr
          exact hN (nf_app.2 ⟨hf, hg, hr⟩)
        rcases isRedex_iff.1 hr with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl | rfl, rfl⟩ |
          ⟨X, rfl, rfl⟩
        · exact absurd (.I _) (s _)
        · exact absurd (.K _ _) (s _)
        · exact absurd (.S _ _ _) (s _)
        · exact absurd (.proj false _ _) (s _)
        · exact absurd (.proj true _ _) (s _)
        · refine ⟨X, rfl, rfl, hg.of_appR, ?_⟩
          rw [one_app, nfb_false hN, h]
          simp [normal_iff.1 hf, normal_iff.1 hg]
      · refine .inr (.inl ⟨hg, ?_⟩)
        rw [one_app, nfb_false hN, h]
        simp [normal_iff.1 hf, nfb_false hg]
    · refine .inl ⟨hf, ?_⟩
      rw [one_app, nfb_false hN, h]
      simp [nfb_false hf]
  | some r =>
    rw [one_of_hd hC h]
    by_cases e : ∃ a, f = .app .D a
    · obtain ⟨a, rfl⟩ := e
      rw [hd_pair] at h
      split at h
      · rename_i a' ha
        cases h
        exact .inl ⟨fun k => not_normal_of_hd hC ha k.of_appR, by rw [one_D, one_of_hd hC ha]⟩
      split at h
      swap; · cases h
      rename_i V _
      by_cases hV : tower V = true
      swap; · simp [hV] at h
      obtain ⟨v, F, hF, rfl⟩ := tower_iff.1 hV
      rw [ite_eq_left hV] at h
      split at h
      · rename_i r' hr
        obtain ⟨Y, rfl, hc, -⟩ := certd_some hC hr
        exact absurd (.col hF (hc.symm.appR _)) (s _)
      split_ifs at h with h₁ h₂
      · cases h
        refine .inr (.inl ⟨fun k => ?_, rfl⟩)
        rcases Bool.or_eq_true_iff.1 h₁ with h₁ | h₁
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h₁
          exact not_normal_of_hd hC hx k
        · have := normal_iff.1 k
          rw [sndNotNf_nfb h₁] at this
          cases this
      · cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₂
        refine .inl ⟨fun k => ?_, ?_⟩
        · have := normal_iff.1 k.of_appR.of_appR
          rw [h₂.2] at this
          cases this
        · rw [one_D]
          exact congrArg (fun x => Tm.app (.app .D x) g)
            (one_prj hC false fun _ _ => prjW_ne_mkPair hF).symm
    · rw [hd_app g fun a h => e ⟨a, h⟩] at h
      split at h
      · rename_i r' hr
        exact absurd (rt_sstep hr) (s _)
      split_ifs at h with h₁
      · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .inr (.inl ⟨not_normal_of_hd hC hx, by rw [one_of_hd hC hx]⟩)
      · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .inl ⟨not_normal_of_hd hC hx, by rw [one_of_hd hC hx]⟩

/-- Replacing the function of an application without strict steps. -/
theorem snf_fun {f f₁ g : Tm} (s : SNf (.app f g)) (hc : Conv f f₁) (s₁ : SNf f₁)
    (hD : ∀ a, f = .app .D a → ∃ a₁, f₁ = .app .D a₁ ∧ SNf a₁) : SNf (.app f₁ g) := by
  have sf : SNf f := fun k hk => s _ (.appL g hk)
  intro k hk
  rcases hk.app_inv with ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨i, _, _, rfl, rfl, -⟩ |
    ⟨_, h, -⟩ | ⟨i, _, rfl, hn, h, -⟩ | ⟨u, _, rfl, h, -⟩ | ⟨v, F, hF, rfl, -⟩
  · cases snf_cst (c := .I) sf trivial .I hc; exact s _ (.I _)
  · obtain ⟨_, rfl⟩ := snf_K sf hc; exact s _ (.K _ _)
  · obtain ⟨_, _, rfl⟩ := snf_S₂ sf hc; exact s _ (.S _ _ _)
  · cases snf_cst sf (atom_prj i) (.prj i) hc; exact s _ (.proj i _ _)
  · exact s₁ _ h
  · cases snf_cst sf (atom_prj i) (.prj i) hc; exact s _ (.arg i hn h)
  · obtain ⟨_, rfl⟩ := snf_D sf hc
    obtain ⟨_, e, q⟩ := hD _ rfl
    cases e
    exact q _ h
  · obtain ⟨a, rfl⟩ := snf_D sf hc
    have ca := conv_D_inj hc
    have sa : SNf a := fun k hk => s _ (.left g hk)
    obtain ⟨F', hF', rfl, -⟩ := eq_prjW_of_snf (v := false :: v) sa hF ca
    have hc' : Conv g (mkSnd (prjW v F)) := by
      rcases sstep_pair_inv hk with ⟨_, q⟩ | ⟨v', F₁, _, e, hd⟩
      · exact absurd q (not_sstep_prjW hF (false :: v))
      · rw [(Tm.app.inj e).2]; exact hd
    exact s _ (.col hF' (hc'.trans
      (conv_prjW (conv_base (v := false :: v) hF hF' ca.symm) (true :: v))))

/-- Replacing the argument of an application without strict steps. -/
theorem snf_arg {f g g₁ : Tm} (s : SNf (.app f g)) (hc : Conv g g₁)
    (hp : ∀ i, f = prj i → SNf g₁ ∧ ∀ x y, g₁ ≠ mkPair x y) : SNf (.app f g₁) := by
  intro k hk
  generalize e : Tm.app f g₁ = t at hk
  cases hk with
  | I => cases e; exact s _ (.I _)
  | K => cases e; exact s _ (.K _ _)
  | S => cases e; exact s _ (.S _ _ _)
  | proj i => cases e; exact (hp i rfl).2 _ _ rfl
  | appL _ h => cases e; exact s _ (.appL _ h)
  | arg i _ h => cases e; exact (hp i rfl).1 _ h
  | left _ h => cases e; exact s _ (.left _ h)
  | col hF h => cases e; exact s _ (.col hF (hc.trans h))

theorem one_conv (hC : Sound C) (t : Tm) : Conv t (one C t) := by
  by_cases h : Normal t
  · rw [one_normal h]; exact .refl _
  · exact reds_conv (.single (one_step hC h))

/-- **The strategy keeps the terms without strict steps**, and makes no new pair among them. -/
theorem snf_one (hC : Sound C) : ∀ (n : ℕ) {t : Tm}, leaves t ≤ n → SNf t →
    SNf (one C t) ∧ ((∀ x y, t ≠ mkPair x y) → ∀ x y, one C t ≠ mkPair x y) := by
  intro n
  induction n with
  | zero => intro t h; have := leaves_pos t; omega
  | succ n ih =>
    intro t ht s
    by_cases hN : Normal t
    · rw [one_normal hN]; exact ⟨s, id⟩
    cases t with
    | app f g =>
      have hf := leaves_pos f
      have hg := leaves_pos g
      simp only [leaves] at ht
      have sf : SNf f := fun k hk => s _ (.appL g hk)
      rcases one_snf hC s hN with ⟨-, e⟩ | ⟨-, e⟩ | ⟨X, rfl, rfl, hX, e⟩ <;> rw [e]
      · refine ⟨snf_fun s (one_conv hC f) (ih (by omega) sf).1 ?_, ?_⟩
        · rintro a rfl
          simp only [leaves] at ht
          exact ⟨_, one_D a, (ih (by omega) fun k hk => s _ (.left g hk)).1⟩
        · intro hn x y e
          obtain ⟨a, rfl⟩ := snf_D sf ((Tm.app.inj e).1 ▸ one_conv hC f)
          exact hn _ _ rfl
      · refine ⟨snf_arg s (one_conv hC g) ?_, ?_⟩
        · rintro i rfl
          have hn : ∀ x y, g ≠ mkPair x y := by rintro x y rfl; exact s _ (.proj i _ _)
          have h := ih (by omega) (t := g) fun k hk => s _ (.arg i hn hk)
          exact ⟨h.1, h.2 hn⟩
        · intro hn x y e
          exact hn _ _ (congrArg (Tm.app · g) (Tm.app.inj e).1)
      · exact ⟨snf_of_normal hX, fun hn => absurd rfl (hn _ _)⟩
    | _ => exact absurd (nf_atom (by trivial)) hN

/-- The orbit of an application without strict steps. -/
theorem orbit_app (hC : Sound C) : ∀ (N n m : ℕ) {f g : Tm}, n + m ≤ N → SNf (.app f g) →
    Normal ((one C)^[n] f) → Normal ((one C)^[m] g) →
      ∃ k, Normal ((one C)^[k] (.app f g)) := by
  intro N
  induction N with
  | zero =>
    intro n m f g h s hf hg
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    by_cases hN : Normal (.app f g)
    · exact ⟨0, hN⟩
    rcases one_snf hC s hN with ⟨h, -⟩ | ⟨h, -⟩ | ⟨X, -, -, hX, e⟩
    exacts [absurd hf h, absurd hg h, ⟨1, by rw [Function.iterate_one, e]; exact hX⟩]
  | succ N ih =>
    intro n m f g h s hf hg
    by_cases hN : Normal (.app f g)
    · exact ⟨0, hN⟩
    have s₁ := (snf_one hC _ le_rfl s).1
    rcases one_snf hC s hN with ⟨h', e⟩ | ⟨h', e⟩ | ⟨X, -, -, hX, e⟩
    · cases n with
      | zero => exact absurd hf h'
      | succ n =>
        rw [e] at s₁
        obtain ⟨k, hk⟩ := ih n m (by omega) s₁ hf hg
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, e]; exact hk⟩
    · cases m with
      | zero => exact absurd hg h'
      | succ m =>
        rw [e] at s₁
        obtain ⟨k, hk⟩ := ih n m (by omega) s₁ hf hg
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, e]; exact hk⟩
    · exact ⟨1, by rw [Function.iterate_one, e]; exact hX⟩

end Strategy

end CLPair
