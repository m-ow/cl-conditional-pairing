module

public import CLPair.Strategy.StrictStep

/-!
# The strategy makes one step

* `hd_atom`, `hd_pair`, `hd_app`, `one_app`: the equations of `hd` and `one`.
* `Active f`: `f` reduces to some `S p q`. `NStep`: a step that never works inside the argument of
  an active function.
* `one_nstep`, `one_step`, `one_normal`: `one C` makes such a step, and fixes the normal forms.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

open Tm (mkPair mkFst mkSnd nfb nfb_app isRedex_iff)
open Relation (ReflTransGen)

variable {C : Tm → Tm → Bool}

/-! ### Equations -/

theorem hd_atom {c : Tm} (hc : Atom c) : hd C c = none := by
  cases c with
  | app => exact hc.elim
  | _ => rw [hd]; all_goals exact nofun

theorem hd_pair (a b : Tm) : hd C (mkPair a b) =
    match hd C a with
    | some a' => some (mkPair a' b)
    | none =>
      match a with
      | .app .D1 V =>
        if tower V then
          match certd C V b with
          | some r => some r
          | none =>
            if (hd C b).isSome || sndNotNf b then some (mkPair (mkFst V) (one C b))
            else if sndNf b && !nfb V then some (mkPair (mkFst (one C V)) b)
            else none
        else none
      | _ => none := by
  rw [hd.eq_def]; rfl

theorem hd_app {f : Tm} (g : Tm) (hf : ∀ a, f ≠ .app .D a) : hd C (.app f g) =
    match rt (.app f g) with
    | some r => some r
    | none =>
      if f = .D1 ∨ f = .D2 then (hd C g).map (.app f ·) else (hd C f).map (.app · g) := by
  rw [hd]
  · rfl
  · exact fun a e => hf a e

theorem one_app (f g : Tm) : one C (.app f g) =
    if nfb (.app f g) then .app f g
    else
      match hd C (.app f g) with
      | some r => r
      | none =>
        if !nfb f then .app (one C f) g
        else if !nfb g then .app f (one C g)
        else
          match f with
          | .app .D (.app .D1 X) => X
          | _ => .app f g := by
  rw [one.eq_def]; rfl

/-! ### Active functions -/

/-- `f` reduces to some `S p q`. -/
def Active (f : Tm) : Prop := ∃ p q, Reds f (.app (.app .S p) q)

theorem Active.of_red {f f' : Tm} (h : Red f f') : Active f' → Active f :=
  fun ⟨p, q, r⟩ => ⟨p, q, .head h r⟩

theorem not_active_atom {c : Tm} (hc : Atom c) : ¬ Active c := by
  rintro ⟨p, q, r⟩
  rcases r.cases_head with rfl | ⟨x, h, -⟩
  · exact hc
  · cases h <;> exact hc

theorem not_active_pairApp (a : Tm) : ¬ Active (.app .D a) := by
  rintro ⟨p, q, r⟩
  generalize e : Tm.app .D a = X at r
  induction r using ReflTransGen.head_induction_on generalizing a with
  | refl => cases e
  | head h _ ih =>
    subst e
    cases h with
    | appL _ h => cases h
    | appR _ h => exact ih _ rfl

/-! ### The steps of the strategy -/

/-- A step outside the arguments of the active functions. -/
inductive NStep : Tm → Tm → Prop where
  | I (t : Tm) : NStep (.app .I t) t
  | K (t u : Tm) : NStep (.app (.app .K t) u) t
  | S (t u v : Tm) : NStep (.app (.app (.app .S t) u) v) (.app (.app t v) (.app u v))
  | fst (t u : Tm) : NStep (mkFst (mkPair t u)) t
  | snd (t u : Tm) : NStep (mkSnd (mkPair t u)) u
  | spL {t u : Tm} : Conv t u → NStep (mkPair (mkFst t) (mkSnd u)) t
  | spR {t u : Tm} : Conv t u → NStep (mkPair (mkFst t) (mkSnd u)) u
  | appL {t t' : Tm} (u : Tm) : NStep t t' → NStep (.app t u) (.app t' u)
  | appR {t u u' : Tm} : ¬ Active t → NStep u u' → NStep (.app t u) (.app t u')

theorem NStep.red {t u : Tm} (h : NStep t u) : Red t u := by
  induction h with
  | I => exact .I _
  | K => exact .K _ _
  | S => exact .S _ _ _
  | fst => exact .fst _ _
  | snd => exact .snd _ _
  | spL h => exact .spL h
  | spR h => exact .spR h
  | appL _ _ ih => exact .appL _ ih
  | appR _ _ ih => exact .appR _ ih

theorem nfb_false_of_red {t u : Tm} (h : Red t u) : nfb t = false := by
  by_contra h'
  exact normal_of_nfb (by simpa using h') ⟨u, h⟩

theorem rt_nstep {t r : Tm} (h : rt t = some r) : NStep t r := by
  unfold rt at h
  split at h <;> first | (cases h; done) | (cases h; constructor)

/-- The certificate gives a legal collapse. -/
theorem certd_some (hC : Sound C) {V b r : Tm} (h : certd C V b = some r) :
    ∃ Y, b = mkSnd Y ∧ Conv V Y ∧ (r = V ∨ r = Y) := by
  unfold certd at h
  split at h
  · rename_i Y
    split_ifs at h with h₁ h₂ h₂
    · exact ⟨Y, rfl, hC _ _ h₂, .inr (Option.some.inj h).symm⟩
    · exact ⟨Y, rfl, (hC _ _ h₂).symm, .inl (Option.some.inj h).symm⟩
  · cases h

theorem sndNotNf_nfb {b : Tm} (h : sndNotNf b = true) : nfb b = false := by
  unfold sndNotNf at h
  split at h
  · simp only [Bool.not_eq_true'] at h
    simp [nfb, h]
  · cases h

theorem hd_one_nstep (hC : Sound C) (n : ℕ) : ∀ t : Tm, leaves t ≤ n →
    (∀ r, hd C t = some r → NStep t r) ∧ (nfb t = false → NStep t (one C t)) := by
  induction n with
  | zero => intro t h; have := leaves_pos t; omega
  | succ n ih =>
    intro t ht
    have atm : ∀ {c : Tm}, Atom c → (∀ r, hd C c = some r → NStep c r) ∧
        (nfb c = false → NStep c (one C c)) := by
      intro c hc
      refine ⟨fun r h => ?_, fun h => ?_⟩
      · rw [hd_atom hc] at h; cases h
      · cases c with
        | app => exact hc.elim
        | _ => cases h
    cases t with
    | app f g =>
      have hf := leaves_pos f
      have hg := leaves_pos g
      simp only [leaves] at ht
      have key : ∀ r, hd C (.app f g) = some r → NStep (.app f g) r := by
        intro r h
        by_cases e : ∃ a, f = .app .D a
        · obtain ⟨a, rfl⟩ := e
          simp only [leaves] at ht
          rw [hd_pair] at h
          split at h
          · rename_i a' ha
            cases h
            exact .appL _ (.appR (not_active_atom trivial) ((ih a (by omega)).1 _ ha))
          split at h
          swap; · cases h
          rename_i V _
          simp only [leaves] at ht
          by_cases hV : tower V = true
          swap; · simp [hV] at h
          rw [ite_eq_left hV] at h
          split at h
          · rename_i r' hr
            cases h
            obtain ⟨Y, rfl, hc, rfl | rfl⟩ := certd_some hC hr
            exacts [.spL hc, .spR hc]
          split_ifs at h with h₁ h₂
          · cases h
            refine .appR (not_active_pairApp _) ((ih g (by omega)).2 ?_)
            rcases Bool.or_eq_true_iff.1 h₁ with h₁ | h₁
            · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h₁
              exact nfb_false_of_red ((ih g (by omega)).1 x hx).red
            · exact sndNotNf_nfb h₁
          · cases h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₂
            exact .appL _ (.appR (not_active_atom trivial)
              (.appR (not_active_atom trivial) ((ih V (by omega)).2 h₂.2)))
        · rw [hd_app g fun a h => e ⟨a, h⟩] at h
          split at h
          · rename_i r' hr
            cases h
            exact rt_nstep hr
          split_ifs at h with h₁
          · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
            refine .appR ?_ ((ih g (by omega)).1 x hx)
            rcases h₁ with rfl | rfl <;> exact not_active_atom trivial
          · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
            exact .appL _ ((ih f (by omega)).1 x hx)
      refine ⟨key, fun h => ?_⟩
      rw [one_app, ite_eq_right (by simp [h])]
      split
      · rename_i r hr; exact key r hr
      rename_i hr
      have rtn : (∀ a, f ≠ .app .D a) → rt (.app f g) = none := fun hf => by
        rw [hd_app g hf] at hr
        split at hr
        · cases hr
        · assumption
      split_ifs with h₁ h₂
      · exact .appL _ ((ih f (by omega)).2 (by simpa using h₁))
      · refine .appR ?_ ((ih g (by omega)).2 (by simpa using h₂))
        rintro ⟨p, q, r⟩
        have := (normal_of_nfb (by simpa using h₁)).eq_of_reds r
        subst this
        cases rtn (fun _ => nofun)
      · have h₁ : nfb f = true := by simpa using h₁
        have h₂ : nfb g = true := by simpa using h₂
        have hx : Tm.IsRedex f g := by
          by_contra hx
          rw [nfb_app.2 ⟨h₁, h₂, hx⟩] at h
          cases h
        rcases isRedex_iff.1 hx with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl | rfl, rfl⟩ |
          ⟨s, rfl, rfl⟩
        · cases rtn (fun _ => nofun)
        · cases rtn (fun _ => nofun)
        · cases rtn (fun _ => nofun)
        · cases rtn (fun _ => nofun)
        · cases rtn (fun _ => nofun)
        · exact .spL (.refl s)
    | _ => exact atm trivial

theorem one_nstep (hC : Sound C) {t : Tm} (h : ¬ Normal t) : NStep t (one C t) :=
  (hd_one_nstep hC _ t le_rfl).2 (by simpa using mt normal_iff.2 h)

/-- The strategy makes one step in every term that is not normal. -/
theorem one_step (hC : Sound C) {t : Tm} (h : ¬ Normal t) : Red t (one C t) :=
  (one_nstep hC h).red

/-- The strategy fixes the normal forms. -/
theorem one_normal {t : Tm} (h : Normal t) : one C t = t := by
  cases t with
  | app f g => rw [one_app, ite_eq_left (normal_iff.1 h)]
  | _ => rw [one]; exact nofun

end Strategy

end CLPair
