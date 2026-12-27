module

public import CLPair.Strategy.Stuck
public import CLPair.Strategy.Orbit

/-!
# The strategy reaches the normal form

* `Ev C t u`: the evaluation goes from `t` to `u`.
* `wait`: on `D(D1 V)b` with `V = π_v F`, `F` functional, and `b = D2 V`, the evaluation collapses
  to `V` or to its normal form.
* `St.advance`: along the strict steps of `t`, the evaluation of `t'` catches up, if `Ch t t'`.
* `reaches`: the orbit of a term with a normal form reaches a normal form.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

open Tm (mkPair mkFst mkSnd nfb nfb_app isRedex_iff IsRedex)
open Relation (ReflTransGen)

variable {C : Tm → Tm → Bool}

/-- The evaluation goes from `t` to `u`. -/
abbrev Ev (C : Tm → Tm → Bool) : Tm → Tm → Prop := ReflTransGen fun a b => hd C a = some b

/-- The same, from terms that are not pairs. -/
abbrev En (C : Tm → Tm → Bool) : Tm → Tm → Prop :=
  ReflTransGen fun a b => hd C a = some b ∧ ∀ x y, a ≠ mkPair x y

theorem Ev.orbit (hC : Sound C) {t u : Tm} (h : Ev C t u) : ∃ n, (one C)^[n] t = u := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head k _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply, one_of_hd hC k]⟩

theorem En.ev {t u : Tm} (h : En C t u) : Ev C t u := h.lift id fun _ _ h => h.1

theorem hd_tower {F : Tm} (hF : Fn F) : ∀ v : List Bool, hd C (prjW v F) = none
  | [] => hd_fn hF
  | i :: v => by
    rw [prjW, hd_prj i fun _ _ => prjW_ne_mkPair hF, hd_tower hF v]; rfl

/-- The evaluation of a waiting pair. -/
theorem hd_wait {v : List Bool} {F : Tm} (hF : Fn F) (b : Tm) :
    hd C (mkPair (mkFst (prjW v F)) b) =
      match certd C (prjW v F) b with
      | some r => some r
      | none =>
        if (hd C b).isSome || sndNotNf b then some (mkPair (mkFst (prjW v F)) (one C b))
        else if sndNf b && !nfb (prjW v F) then some (mkPair (mkFst (one C (prjW v F))) b)
        else none := by
  rw [hd_pair, show hd C (mkFst (prjW v F)) = none from hd_tower hF (false :: v)]
  simp only [tower_prjW hF v, ite_true]
  cases certd C (prjW v F) b <;> rfl

theorem one_tower (hC : Sound C) {v : List Bool} {F : Tm} (hF : Fn F) :
    ∃ F', Fn F' ∧ one C (prjW v F) = prjW v F' := by
  obtain ⟨F', h, e, -⟩ := eq_prjW_of_snf (snf_one hC _ le_rfl fun _ => not_sstep_prjW hF v).1 hF
    (one_conv hC (prjW v F)).symm
  exact ⟨F', h, e⟩

/-- The certificate gives the first component, or the normal form of both. -/
theorem certd_done (hC : Sound C) {V b r : Tm} (h : certd C V b = some r) :
    r = V ∨ (Normal r ∧ Conv V r) := by
  unfold certd at h
  split at h
  · split_ifs at h with h₁ h₂ h₂
    · cases h; exact .inr ⟨normal_iff.2 h₁, hC _ _ h₂⟩
    · cases h; exact .inl rfl
  · cases h

/-- The result of a collapse. -/
def Done (V r : Tm) : Prop := r = V ∨ (Normal r ∧ Conv V r)

/-- The second component is `D2 Y` with `Y` normal: the evaluation works in `V`. -/
theorem wait_fst (hC : Sound C) (hR : ∀ V, Normal V → C V V = true)
    {v : List Bool} {Y : Tm} (hY : Normal Y) (nY : ∀ x y, Y ≠ mkPair x y) :
    ∀ (n : ℕ) {F : Tm}, Fn F → Conv (prjW v F) Y →
      (Normal ((one C)^[n] (prjW v F)) ∨ C ((one C)^[n] (prjW v F)) Y = true) →
      Ev C (mkPair (mkFst (prjW v F)) (mkSnd Y)) Y := by
  have hY' := normal_iff.1 hY
  have coll : ∀ {F : Tm}, Fn F → C (prjW v F) Y = true →
      Ev C (mkPair (mkFst (prjW v F)) (mkSnd Y)) Y := fun hF k =>
    .single (by rw [hd_wait hF]; simp [certd, hY', k])
  intro n
  induction n with
  | zero =>
    intro F hF h k
    refine coll hF ?_
    rcases k with k | k
    · have e : prjW v F = Y := Normal.eq_of_conv k hY h
      rw [e]; exact hR _ hY
    · exact k
  | succ n ih =>
    intro F hF h k
    by_cases k' : C (prjW v F) Y = true
    · exact coll hF k'
    have hV : ¬ Normal (prjW v F) := fun hV => k' (by rw [hV.eq_of_conv hY h]; exact hR _ hY)
    have h₂ : hd C (mkSnd Y) = none := by
      cases e : hd C (mkSnd Y) with
      | none => rfl
      | some r => exact absurd (normal_prj hY nY true) (not_normal_of_hd hC e)
    obtain ⟨F', hF', e⟩ := one_tower hC (v := v) hF
    refine .head (b := mkPair (mkFst (prjW v F')) (mkSnd Y)) ?_
      (ih hF' (e ▸ (one_conv hC _).symm.trans h) ?_)
    · rw [hd_wait hF, h₂]
      simp [certd, hY', k', sndNotNf, sndNf, nfb_false hV, e]
    · rwa [Function.iterate_succ_apply, e] at k

/-- An orbit reaches a normal form, or a certificate for any equal term. -/
theorem clock (hC : Sound C) (hK : Clock C) {Z V : Tm} (h : Conv Z V) :
    ∃ n, Normal ((one C)^[n] Z) ∨ C ((one C)^[n] Z) V = true := by
  by_cases k : ∃ n, Normal ((one C)^[n] Z)
  · exact k.imp fun _ => .inl
  · exact (hK _ _ h (orbit_injective hC fun n q => k ⟨n, q⟩)).imp fun _ => .inr

/-- The second component is `D2 Y`: the evaluation works in `Y`. -/
theorem wait_snd (hC : Sound C) (hK : Clock C) (hR : ∀ V, Normal V → C V V = true)
    {v : List Bool} {F : Tm} (hF : Fn F) :
    ∀ (n : ℕ) {G : Tm}, Fn G → Conv (prjW v G) (prjW v F) →
      (Normal ((one C)^[n] (prjW v G)) ∨ C ((one C)^[n] (prjW v G)) (prjW v F) = true) →
      ∃ r, Ev C (mkPair (mkFst (prjW v F)) (mkSnd (prjW v G))) r ∧ Done (prjW v F) r := by
  intro n
  have base : ∀ {G : Tm}, Fn G → Conv (prjW v G) (prjW v F) → Normal (prjW v G) →
      ∃ r, Ev C (mkPair (mkFst (prjW v F)) (mkSnd (prjW v G))) r ∧ Done (prjW v F) r := by
    intro G hG h hN
    obtain ⟨m, k⟩ := clock hC hK h.symm
    exact ⟨_, wait_fst hC hR hN (fun _ _ => prjW_ne_mkPair hG) m hF h.symm k, .inr ⟨hN, h.symm⟩⟩
  have coll : ∀ {G : Tm}, ¬ Normal (prjW v G) → C (prjW v G) (prjW v F) = true →
      ∃ r, Ev C (mkPair (mkFst (prjW v F)) (mkSnd (prjW v G))) r ∧ Done (prjW v F) r :=
    fun hN k => ⟨_, .single (by rw [hd_wait hF]; simp [certd, nfb_false hN, k]), .inl rfl⟩
  induction n with
  | zero =>
    intro G hG h k
    by_cases hN : Normal (prjW v G)
    · exact base hG h hN
    · exact coll hN (k.resolve_left hN)
  | succ n ih =>
    intro G hG h k
    by_cases hN : Normal (prjW v G)
    · exact base hG h hN
    by_cases k' : C (prjW v G) (prjW v F) = true
    · exact coll hN k'
    obtain ⟨G', hG', e⟩ := one_tower hC (v := v) hG
    rw [Function.iterate_succ_apply, e] at k
    obtain ⟨r, h₁, h₂⟩ := ih hG' (e ▸ (one_conv hC _).symm.trans h) k
    refine ⟨r, .head (b := mkPair (mkFst (prjW v F)) (mkSnd (prjW v G'))) ?_ h₁, h₂⟩
    rw [hd_wait hF, show one C (mkSnd (prjW v G)) = mkSnd (prjW v G') by
      rw [← e]; exact one_prj hC true fun _ _ => prjW_ne_mkPair hG]
    simp [certd, nfb_false hN, k', sndNotNf]

/-- **The waiting pair.** -/
theorem wait (hC : Sound C) (hK : Clock C) (hR : ∀ V, Normal V → C V V = true)
    {v : List Bool} {F G b : Tm} (hF : Fn F) (hG : Fn G) (h : Conv (prjW v G) (prjW v F))
    (r : Ev C b (mkSnd (prjW v G))) :
    ∃ r, Ev C (mkPair (mkFst (prjW v F)) b) r ∧ Done (prjW v F) r := by
  induction r using ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨n, k⟩ := clock hC hK h
    exact wait_snd hC hK hR hF n hG h k
  | @head b b' e _ ih =>
    cases k : certd C (prjW v F) b with
    | some r => exact ⟨r, .single (by rw [hd_wait hF, k]), certd_done hC k⟩
    | none =>
      obtain ⟨r, h₁, h₂⟩ := ih
      exact ⟨r, .head (by rw [hd_wait hF, k]; simp [e, one_of_hd hC e]) h₁, h₂⟩

theorem Ch.done {V V' r : Tm} (h : Ch V V') (d : Done V' r) : Ch V r := by
  rcases d with rfl | ⟨n, c⟩
  exacts [h, .nf (h.conv.trans c) n]

/-- **Along the strict steps of `t`, the evaluation of `t'` catches up.** -/
theorem St.advance (hC : Sound C) (hK : Clock C)
    (hR : ∀ V, Normal V → C V V = true) {b : Bool} {t k : Tm} (s : St b t k) :
    ∀ {t' : Tm}, Ch t t' → ∃ u, Ch k u ∧ Ev C t' u ∧
      (b = false → (∀ x y, t' ≠ mkPair x y) → En C t' u) := by
  have one : ∀ {k t' u : Tm} {b : Bool}, Ch k u → hd C t' = some u →
      ∃ u, Ch k u ∧ Ev C t' u ∧ (b = false → (∀ x y, t' ≠ mkPair x y) → En C t' u) :=
    fun h e => ⟨_, h, .single e, fun _ n => .single ⟨e, n⟩⟩
  have nil : ∀ {k t' : Tm} {b : Bool}, Ch k t' →
      ∃ u, Ch k u ∧ Ev C t' u ∧ (b = false → (∀ x y, t' ≠ mkPair x y) → En C t' u) :=
    fun h => ⟨_, h, .refl, fun _ _ => .refl⟩
  induction s with
  | I t =>
    intro t' c
    cases c with
    | atom h => exact h.elim
    | nf h hN => exact nil (.nf_step h hN (.I _))
    | app h h' =>
      cases h.of_atom trivial
      exact one h' (by rw [hd_app (f := .I) _ fun _ => nofun]; rfl)
  | K t u =>
    intro t' c
    cases c with
    | atom h => exact h.elim
    | nf h hN => exact nil (.nf_step h hN (.K _ _))
    | app h h' =>
      obtain ⟨_, rfl, h₂⟩ := h.of_K
      exact one h₂ (by rw [hd_app (f := .app .K _) _ fun _ => nofun]; rfl)
  | S t u v =>
    intro t' c
    cases c with
    | atom h => exact h.elim
    | nf h hN => exact nil (.nf_step h hN (.S _ _ _))
    | app h h' =>
      obtain ⟨_, _, rfl, h₁, h₂⟩ := h.of_S₂
      exact one (.app (.app h₁ h') (.app h₂ h'))
        (by rw [hd_app (f := .app (.app .S _) _) _ fun _ => nofun]; rfl)
  | proj i a b =>
    intro t' c
    cases c with
    | atom h => exact h.elim
    | nf h hN => exact nil (.nf_step h hN (.proj _ _ _))
    | app h h' =>
      cases h.of_atom (atom_prj i)
      rcases h'.of_pair with ⟨a', b', rfl, h₁, h₂⟩ | ⟨hN, h, hn⟩
      · refine one (u := sel i a' b') ?_ ?_
        · cases i
          exacts [h₁, h₂]
        · rw [hd_app _ fun a e => prj_ne_app e]; cases i <;> rfl
      · exact nil (.nf ((conv_proj i a b).symm.trans (h.appR _)) (normal_prj hN hn i))
  | appL G s ih =>
    intro t' c
    cases c with
    | atom h => exact h.elim
    | nf h hN => exact nil (.nf_step h hN (.appL _ s.sstep))
    | @app _ _ _ g' h h' =>
      obtain ⟨u, h₁, r, -⟩ := ih h
      have r : En C (.app _ g') (.app u g') := r.lift (Tm.app · g') fun a b e =>
        ⟨hd_appL _ e, fun x y k => by rw [(Tm.app.inj k).1, hd_D] at e; cases e⟩
      exact ⟨_, .app h₁ h', r.ev, fun _ _ => r⟩
  | arg i hn s ih =>
    intro t' c
    cases c with
    | atom h => exact h.elim
    | nf h hN => exact nil (.nf_step h hN (.arg _ hn s.sstep))
    | @app _ _ _ g' h h' =>
      cases h.of_atom (atom_prj i)
      by_cases e : ∃ x y, g' = mkPair x y
      · obtain ⟨x, y, rfl⟩ := e
        exact nil (.app h (h'.pair_step hn s.sstep))
      · obtain ⟨u, h₁, -, r⟩ := ih h'
        have r : En C (.app (prj i) g') (.app (prj i) u) :=
          (r rfl fun x y k => e ⟨x, y, k⟩).lift (Tm.app (prj i)) fun a b e =>
            ⟨by rw [hd_prj i e.2, e.1]; rfl, fun x y k => prj_ne_app (Tm.app.inj k).1⟩
        exact ⟨_, .app h h₁, r.ev, fun _ _ => r⟩
  | left v s ih =>
    intro t' c
    rcases c.of_pair with ⟨a', b', rfl, h, h'⟩ | ⟨hN, h, -⟩
    · obtain ⟨u, h₁, r, -⟩ := ih h
      exact ⟨mkPair u b', .app (.app (.refl _) h₁) h',
        r.lift (mkPair · b') fun _ _ e => hd_left _ e, fun _ n => absurd rfl (n _ _)⟩
    · exact nil (.nf_step h hN (.left _ s.sstep))
  | @col v F F' d hF hF' s e ih =>
    intro t' c
    rcases c.of_pair with ⟨a', b', rfl, h, h'⟩ | ⟨hN, h, -⟩
    · obtain ⟨F₁, h₁, rfl⟩ := Ch.tower (v := false :: v) hF h
      have cV : Conv (prjW v F) (prjW v F₁) :=
        conv_prjW (conv_base (v := false :: v) hF h₁ h.conv) v
      have hV : Ch (prjW v F) (prjW v F₁) := by
        generalize e : prjW (false :: v) F₁ = y at h
        cases h with
        | atom h => exact h.elim
        | app _ h => cases e; exact h
        | nf _ hN => subst e; exact .nf cV hN.of_appR
      obtain ⟨u, k, r, -⟩ := ih h'
      obtain ⟨G, hG, rfl⟩ := Ch.tower (v := true :: v) hF' k
      have cG : Conv (prjW v F') (prjW v G) :=
        conv_prjW (conv_base (v := true :: v) hF' hG k.conv) v
      obtain ⟨r, r', q⟩ := wait hC hK hR h₁ hG ((cG.symm.trans e.symm).trans cV) r
      exact ⟨r, hV.done q, r', fun _ n => absurd rfl (n _ _)⟩
    · exact nil (.nf_step h hN (St.col hF hF' s e).sstep)
  | refl t => exact fun c => nil c
  | head _ _ ih₁ ih₂ =>
    intro t' c
    obtain ⟨u, h, r, -⟩ := ih₁ c
    obtain ⟨w, h, r', -⟩ := ih₂ h
    exact ⟨w, h, r.trans r', nofun⟩

/-- The orbit of a term that is evaluated part by part reaches a normal form. -/
theorem H.orbit (hC : Sound C) (hK : Clock C)
    (hR : ∀ V, Normal V → C V V = true) {t : Tm} (h : H t) :
    ∀ t', Ch t t' → ∃ n, Normal ((one C)^[n] t') := by
  induction h with
  | @mk t s r hs _ _ ihf ihg =>
    intro t' c
    obtain ⟨u, k, q, -⟩ := r.advance hC hK hR c
    obtain ⟨n, rfl⟩ := q.orbit hC
    have : ∃ m, Normal ((one C)^[m] ((one C)^[n] t')) := by
      have su := k.snf hs
      generalize (one C)^[n] t' = u at k su
      cases k with
      | atom h => exact ⟨0, nf_atom h⟩
      | nf _ hN => exact ⟨0, hN⟩
      | app h h' =>
        obtain ⟨n, hn⟩ := ihf _ _ rfl _ h
        obtain ⟨m, hm⟩ := ihg _ _ rfl _ h'
        exact orbit_app hC _ n m le_rfl su hn hm
    obtain ⟨m, h⟩ := this
    exact ⟨m + n, by rwa [Function.iterate_add_apply]⟩

/-- **The strategy reaches a normal form** from every term that has one, for a sound certificate
that is reflexive on the normal forms and complete along the orbits without repetitions. -/
theorem reaches {C : Tm → Tm → Bool} (hC : Sound C) (hK : Clock C)
    (hR : ∀ V, Normal V → C V V = true) {t N : Tm} (h : Conv t N) (hN : Normal N) :
    ∃ n, Normal ((one C)^[n] t) :=
  (H_of_normal h hN).orbit hC hK hR t (.refl t)

end Strategy

end CLPair
