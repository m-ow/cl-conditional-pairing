module

public import CLPair.Strategy.StrictStep
public import CLPair.Strategy.Coding

/-!
# The strategy as a fixed point

`hdB C h o` and `oneB r o` are the bodies of `hd C` and `one C`, without recursion: `h` and `o`
stand for the values on smaller terms. They read `h`, `o` and the first argument of `C` only on
terms with a smaller code (`hdB_congr`, `oneB_congr`), so `hd C` and `one C` are the only solution
(`eq_hd_one`). If `C` is correct on terms with a smaller code, then `t` and `one C t` are
convertible (`conv_hd_one`).
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

namespace Cert

open Tm

/-- `rt (.app f g)` by equations. -/
def rtB (f g : Tm) : Option Tm :=
  if f = .I then some g
  else if f = .app .K f.arg then some f.arg
  else if f = .app (.app .S f.fn.arg) f.arg then
    some (.app (.app f.fn.arg g) (.app f.arg g))
  else if f = .D1 ∧ g = mkPair g.fn.arg g.arg then some g.fn.arg
  else if f = .D2 ∧ g = mkPair g.fn.arg g.arg then some g.arg
  else none

theorem rtB_eq (f g : Tm) : rtB f g = rt (.app f g) := by
  unfold rt
  split
  · rename_i h; cases h; simp [rtB]
  · rename_i h; cases h; simp [rtB]
  · rename_i h; cases h; simp [rtB]
  · rename_i h; cases h; simp [rtB]
  · rename_i h; cases h; simp [rtB]
  · rename_i h₁ h₂ h₃ h₄ h₅
    unfold rtB
    rw [ite_eq_right fun h => h₁ g (by rw [h]), ite_eq_right fun h => h₂ _ g (by rw [← h]),
      ite_eq_right fun h => h₃ _ _ g (by rw [← h]),
      ite_eq_right fun h => h₄ _ _ (congrArg₂ Tm.app h.1 h.2),
      ite_eq_right fun h => h₅ _ _ (congrArg₂ Tm.app h.1 h.2)]

/-- The body of `hd` on the pair `D a b`. -/
def pairB (C : Tm → Tm → Bool) (h : Tm → Option Tm) (o : Tm → Tm) (a b : Tm) : Option Tm :=
  if (h a).isSome = true then some (mkPair ((h a).getD .I) b)
  else if a = .app .D1 a.arg ∧ tower a.arg = true then
    if b = .app .D2 b.arg ∧ nfb b.arg = true ∧ C a.arg b.arg = true then some b.arg
    else if b = .app .D2 b.arg ∧ ¬ nfb b.arg = true ∧ C b.arg a.arg = true then some a.arg
    else if (h b).isSome = true ∨ (b = .app .D2 b.arg ∧ ¬ nfb b.arg = true) then
      some (mkPair (mkFst a.arg) (o b))
    else if (b = .app .D2 b.arg ∧ nfb b.arg = true) ∧ ¬ nfb a.arg = true then
      some (mkPair (mkFst (o a.arg)) b)
    else none
  else none

/-- The body of `hd` on `f g`. -/
def appB (C : Tm → Tm → Bool) (h : Tm → Option Tm) (o : Tm → Tm) (f g : Tm) : Option Tm :=
  if f = .app .D f.arg then pairB C h o f.arg g
  else if (rtB f g).isSome = true then rtB f g
  else if f = .D1 ∨ f = .D2 then
    if (h g).isSome = true then some (.app f ((h g).getD .I)) else none
  else if (h f).isSome = true then some (.app ((h f).getD .I) g) else none

/-- The body of `hd`. -/
def hdB (C : Tm → Tm → Bool) (h : Tm → Option Tm) (o : Tm → Tm) (t : Tm) : Option Tm :=
  t.elim none (appB C h o)

/-- The body of `one` on `f g`; `r` is the value of `hd`. -/
def stepB (r : Option Tm) (o : Tm → Tm) (f g : Tm) : Tm :=
  if nfb (.app f g) = true then .app f g
  else if r.isSome = true then r.getD .I
  else if ¬ nfb f = true then .app (o f) g
  else if ¬ nfb g = true then .app f (o g)
  else if f = .app .D (.app .D1 f.arg.arg) then f.arg.arg
  else .app f g

/-- The body of `one`. -/
def oneB (r : Option Tm) (o : Tm → Tm) (t : Tm) : Tm := t.elim t (stepB r o)

/-! ### The equations -/

variable {C : Tm → Tm → Bool}

theorem hd_pair (a b : Tm) : hd C (.app (.app .D a) b) = pairB C (hd C) (one C) a b := by
  by_cases ha' : ∃ V, a = .app .D1 V
  · obtain ⟨V, rfl⟩ := ha'
    rw [hd.eq_1]
    unfold pairB
    cases ha : hd C (.app .D1 V) with
    | some a' => simp
    | none =>
      by_cases hV : tower V = true
      · by_cases hb : ∃ Y, b = .app .D2 Y
        · obtain ⟨Y, rfl⟩ := hb
          simp only [certd, sndNotNf, sndNf]
          by_cases h₁ : nfb Y = true <;> by_cases h₂ : C V Y = true <;>
            by_cases h₃ : C Y V = true <;> by_cases h₄ : nfb V = true <;>
              simp [hV, h₁, h₂, h₃, h₄]
        · have hb' : ¬ b = .app .D2 b.arg := fun h => hb ⟨_, h⟩
          have e₁ : certd C V b = none := by
            unfold certd; split
            · exact absurd ⟨_, rfl⟩ hb
            · rfl
          have e₂ : sndNotNf b = false := by
            unfold sndNotNf; split
            · exact absurd ⟨_, rfl⟩ hb
            · rfl
          have e₃ : sndNf b = false := by
            unfold sndNf; split
            · exact absurd ⟨_, rfl⟩ hb
            · rfl
          simp [e₁, e₂, e₃, hb', hV]
      · simp [hV]
  · have h : ¬ a = .app .D1 a.arg := fun h => ha' ⟨_, h⟩
    rw [hd.eq_2 _ _ _ fun V h => ha' ⟨V, h⟩]
    cases ha : hd C a <;> simp [pairB, ha, h]

theorem hd_app {f : Tm} (hf : ∀ a, f ≠ .app .D a) (g : Tm) :
    hd C (.app f g) = appB C (hd C) (one C) f g := by
  rw [hd.eq_3 _ _ _ hf]
  unfold appB
  rw [rtB_eq, ite_eq_right (hf _)]
  cases h : rt (.app f g) with
  | some r => simp
  | none =>
    by_cases h' : f = .D1 ∨ f = .D2
    · cases h₁ : hd C g <;> simp [h']
    · cases h₁ : hd C f <;> simp [h']

theorem hd_eq (t : Tm) : hd C t = hdB C (hd C) (one C) t := by
  cases t with
  | app f g =>
    change _ = appB _ _ _ _ _
    by_cases hf : ∃ a, f = .app .D a
    · obtain ⟨a, rfl⟩ := hf
      rw [hd_pair]
      simp [appB]
    · exact hd_app (fun a h => hf ⟨a, h⟩) g
  | _ => exact hd.eq_4 _ _ (by simp) (by simp)

theorem one_eq (t : Tm) : one C t = oneB (hd C t) (one C) t := by
  cases t with
  | app f g =>
    change _ = stepB _ _ _ _
    unfold stepB
    by_cases hf : ∃ X, f = .app .D (.app .D1 X)
    · obtain ⟨X, rfl⟩ := hf
      rw [one.eq_1]
      cases hd C (.app (.app .D (.app .D1 X)) g) <;> simp
    · have h : ¬ f = .app .D (.app .D1 f.arg.arg) := fun h => hf ⟨_, h⟩
      rw [one.eq_2 _ _ _ fun X h => hf ⟨X, h⟩]
      cases hd C (.app f g) <;> simp [h]
  | _ => exact one.eq_3 _ _ (by simp)

/-! ### The fixed point is unique -/

theorem hdB_congr {C' : Tm → Tm → Bool} {h h' : Tm → Option Tm} {o o' : Tm → Tm} {t : Tm}
    (hC : ∀ Y V, code Y < code t → C Y V = C' Y V)
    (hh : ∀ x, code x < code t → h x = h' x)
    (ho : ∀ x, code x < code t → o x = o' x) : hdB C h o t = hdB C' h' o' t := by
  cases t with
  | app f g =>
    have hf := code_lt_appL f g
    have hg := code_lt_appR f g
    change appB _ _ _ _ _ = appB _ _ _ _ _
    unfold appB
    refine ite_congr rfl (fun h₁ => ?_) fun _ => ?_
    · have ha : code f.arg < code (.app f g) := by
        have := code_lt_appR .D f.arg
        rw [← h₁] at this; omega
      generalize f.arg = a at ha
      unfold pairB
      rw [hh _ ha, hh _ hg, ho _ hg]
      by_cases h₂ : a = .app .D1 a.arg
      · have hV : code a.arg < code (.app f g) := by
          have := code_lt_appR .D1 a.arg
          rw [← h₂] at this; omega
        rw [hC _ _ hV, ho _ hV]
        by_cases h₃ : g = .app .D2 g.arg
        · have hY : code g.arg < code (.app f g) := by
            have := code_lt_appR .D2 g.arg
            rw [← h₃] at this; omega
          rw [hC _ _ hY]
        · simp [h₃]
      · simp [h₂]
    · rw [hh _ hf, hh _ hg]
  | _ => rfl

theorem oneB_congr {r : Option Tm} {o o' : Tm → Tm} {t : Tm}
    (ho : ∀ x, code x < code t → o x = o' x) : oneB r o t = oneB r o' t := by
  cases t with
  | app f g =>
    change stepB _ _ _ _ = stepB _ _ _ _
    unfold stepB
    rw [ho _ (code_lt_appL f g), ho _ (code_lt_appR f g)]
  | _ => rfl

theorem eq_hd_one {h : Tm → Option Tm} {o : Tm → Tm} (hh : ∀ t, h t = hdB C h o t)
    (ho : ∀ t, o t = oneB (h t) o t) (t : Tm) : h t = hd C t ∧ o t = one C t := by
  induction hn : code t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    subst hn
    have e : h t = hd C t := by
      rw [hh, hd_eq]
      exact hdB_congr (fun _ _ _ => rfl) (fun x hx => (ih _ hx x rfl).1)
        fun x hx => (ih _ hx x rfl).2
    refine ⟨e, ?_⟩
    rw [ho, one_eq, e]
    exact oneB_congr fun x hx => (ih _ hx x rfl).2

/-! ### A step keeps the class of conversion -/

theorem conv_rt {t r : Tm} (h : rt t = some r) : Conv t r := by
  unfold rt at h
  split at h <;> cases h
  exacts [.red (.I _), .red (.K _ _), .red (.S _ _ _), .red (.fst _ _), .red (.snd _ _)]

theorem conv_pair {a a' b b' : Tm} (h : Conv a a') (h' : Conv b b') :
    Conv (mkPair a b) (mkPair a' b') := conv_app (conv_app (.refl _) h) h'

theorem conv_hd_one {t : Tm}
    (hC : ∀ Y V, code Y < code t → C Y V = true → Conv Y V) :
    (∀ r, hd C t = some r → Conv t r) ∧ Conv t (one C t) := by
  induction hn : code t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    subst hn
    have ih' : ∀ x, code x < code t →
        (∀ r, hd C x = some r → Conv x r) ∧ Conv x (one C x) :=
      fun x hx => ih _ hx (fun Y V hY => hC Y V (hY.trans hx)) rfl
    have key : ∀ r, hd C t = some r → Conv t r := by
      intro r hr
      cases t with
      | app f g =>
        have hf := code_lt_appL f g
        have hg := code_lt_appR f g
        by_cases h₁ : ∃ a, f = .app .D a
        · obtain ⟨a, rfl⟩ := h₁
          have ha := (code_lt_appR .D a).trans hf
          rw [hd_pair] at hr
          unfold pairB at hr
          split at hr
          · rename_i h
            obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 h
            rw [ha'] at hr
            cases hr
            exact conv_pair ((ih' a ha).1 _ ha') (.refl _)
          split at hr
          · rename_i h
            obtain ⟨h, -⟩ := h
            generalize a.arg = V at h hr
            subst h
            have hV := (code_lt_appR .D1 V).trans ha
            have col : ∀ Y, Conv V Y → Conv (mkPair (mkFst V) (mkSnd Y)) V := fun Y h =>
              (conv_pair (.refl _) (conv_app (.refl _) h.symm)).trans (.sp V)
            split at hr
            · rename_i h
              obtain ⟨h, -, hc⟩ := h
              generalize g.arg = Y at h hr hc
              subst h; cases hr
              have hc := hC _ _ hV hc
              exact (col _ hc).trans hc
            split at hr
            · rename_i h
              obtain ⟨h, -, hc⟩ := h
              generalize g.arg = Y at h hr hc
              subst h; cases hr
              exact col _ (hC _ _ ((code_lt_appR .D2 Y).trans hg) hc).symm
            split at hr
            · cases hr
              exact conv_pair (.refl _) (ih' g hg).2
            split at hr
            · cases hr
              exact conv_pair (conv_app (.refl _) (ih' V hV).2) (.refl _)
            · cases hr
          · cases hr
        · rw [hd_app (fun a h => h₁ ⟨a, h⟩)] at hr
          unfold appB at hr
          rw [rtB_eq] at hr
          split at hr
          · rename_i h; exact absurd ⟨_, h⟩ h₁
          split at hr
          · exact conv_rt hr
          split at hr
          · split at hr
            · rename_i h
              obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 h
              rw [hg'] at hr
              cases hr
              exact conv_app (.refl _) ((ih' g hg).1 _ hg')
            · cases hr
          · split at hr
            · rename_i h
              obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.1 h
              rw [hf'] at hr
              cases hr
              exact conv_app ((ih' f hf).1 _ hf') (.refl _)
            · cases hr
      | _ => rw [hd_eq] at hr; cases hr
    refine ⟨key, ?_⟩
    rw [one_eq]
    cases t with
    | app f g =>
      change Conv _ (stepB _ _ _ _)
      unfold stepB
      split
      · exact .refl _
      rename_i hn
      split
      · rename_i h
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
        rw [hr]
        exact key r hr
      split
      · exact conv_app (ih' f (code_lt_appL f g)).2 (.refl _)
      rename_i hf
      split
      · exact conv_app (.refl _) (ih' g (code_lt_appR f g)).2
      rename_i hg
      split
      · rename_i h
        generalize f.arg.arg = X at h
        subst h
        have hr : IsRedex (.app .D (.app .D1 X)) g := by
          by_contra hr
          exact hn (nfb_app.2 ⟨not_not.1 hf, not_not.1 hg, hr⟩)
        rcases isRedex_iff.1 hr with h | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h | h, -⟩ | ⟨s, h, rfl⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
          exact .sp _
      · exact .refl _
    | _ => exact .refl _

end Cert

end Strategy

end CLPair
