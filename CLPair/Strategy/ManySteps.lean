module

public import CLPair.Strategy.Certificate
public import CLPair.Strategy.Orbit

/-!
# An effective strategy that makes several steps at a time

* `lmo`: contracts the leftmost outermost redex; the pairing rule only with identical components.
* `lmo_ne`: the iteration of `lmo` never repeats a term, unless it reaches a normal form.
* `jump M`: looks, among the numbers up to `code M`, for the code of a derivation of `Z = N` with `N`
  normal and `Z` a term from which `lmo` arrives at `M`. If there is one, `jump M = N`; if not,
  `jump M = lmo M`.
* `manySteps`: `jump` is primitive recursive and reaches the normal form of every term that has one.

This proof is much shorter than that of `effectiveStrategy`, where the strategy makes one step at a
time, and it does not depend on it.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

open Tm (mkPair mkFst mkSnd nfb nfb_app isRedex_iff IsRedex elim)
open Relation (TransGen)

/-! ### Leftmost outermost reduction -/

/-- The contractum of the redex `f g`. -/
def contr (f g : Tm) : Tm := (Cert.rtB f g).getD g.arg

/-- Contracts the leftmost outermost redex. -/
def lmo : Tm → Tm
  | .app f g =>
    if IsRedex f g then contr f g else if nfb f = true then .app f (lmo g) else .app (lmo f) g
  | t => t

theorem not_active_of_normal {f g : Tm} (hf : nfb f = true) (h : ¬ IsRedex f g) : ¬ Active f := by
  rintro ⟨p, q, hr⟩
  have := (normal_of_nfb hf).eq_of_reds hr
  exact h (isRedex_iff.2 (.inr (.inr (.inl ⟨p, q, this.symm⟩))))

theorem lmo_nstep {t : Tm} (h : nfb t = false) : NStep t (lmo t) := by
  induction t with
  | app f g ihf ihg =>
    unfold lmo
    split_ifs with h₁ h₂
    · rcases isRedex_iff.1 h₁ with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl | rfl, rfl⟩ |
        ⟨s, rfl, rfl⟩
      all_goals simp only [contr, Cert.rtB_eq, rt, Option.getD_some, Option.getD_none, Tm.arg_app]
      exacts [.I _, .K _ _, .S _ _ _, .fst _ _, .snd _ _, .spL (.refl s)]
    · refine .appR (not_active_of_normal h₂ h₁) (ihg ?_)
      by_contra h₃
      exact absurd (nfb_app.2 ⟨h₂, by simpa using h₃, h₁⟩) (by simp [h])
    · exact .appL _ (ihf (by simpa using h₂))
  | _ => exact absurd h (by simp [nfb])

theorem nfb_eq_false {t : Tm} (h : ¬ Normal t) : nfb t = false := by
  simpa using fun h' => h (normal_of_nfb h')

/-- Two terms of the orbit are different, if there is no normal form before the second. -/
theorem lmo_ne {t : Tm} {i j : ℕ} (hij : i < j) (h : ∀ n < j, ¬ Normal (lmo^[n] t)) :
    lmo^[i] t ≠ lmo^[j] t := by
  intro e
  let m := (Finset.range j).sup fun n => leaves (lmo^[n] t)
  have step : ∀ n < j, wt m (lmo^[n + 1] t) < wt m (lmo^[n] t) := fun n hn => by
    rw [Function.iterate_succ_apply']
    exact (lmo_nstep (nfb_eq_false (h n hn))).wt_lt
      (Finset.le_sup (f := fun n => leaves (lmo^[n] t)) (Finset.mem_range.2 hn))
  have dec : ∀ d, i + d + 1 ≤ j → wt m (lmo^[i + d + 1] t) < wt m (lmo^[i] t) := by
    intro d
    induction d with
    | zero => intro hd; exact step i (by omega)
    | succ d ih => intro hd; exact (step (i + d + 1) (by omega)).trans (ih (by omega))
  have := dec (j - i - 1) (by omega)
  rw [show i + (j - i - 1) + 1 = j by omega] at this
  exact this.ne (congrArg (wt m) e.symm)

/-- Among the first `k + 1` terms of the orbit there is a normal one, or one with code `≥ k`. -/
theorem exists_large (t : Tm) (k : ℕ) :
    (∃ n ≤ k, Normal (lmo^[n] t)) ∨ ∃ n ≤ k, k ≤ code (lmo^[n] t) := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  have hm : ∀ n ∈ Finset.range (k + 1), code (lmo^[n] t) ∈ Finset.range k := fun n hn =>
    Finset.mem_range.2 (h₂ n (by have := Finset.mem_range.1 hn; omega))
  obtain ⟨a, ha, b, hb, hab, e⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hm
  have e' : lmo^[a] t = lmo^[b] t := codeEquiv.injective e
  have := Finset.mem_range.1 ha
  have := Finset.mem_range.1 hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact lmo_ne h (fun n hn => h₁ n (by omega)) e'
  · exact lmo_ne h (fun n hn => h₁ n (by omega)) e'.symm

/-! ### The jump -/

/-- A term `Z`, a term `N` and a list of equations. -/
abbrev Pf : Type := Tm × Tm × List (Tm × Tm)

/-- The number `w` read as an element of `Pf`. -/
def pf (w : ℕ) : Pf := (Encodable.decode w : Option Pf).getD (.I, .I, [])

/-- `w` codes a derivation of `Z = N` with `N` normal, and `lmo` leads from `Z` to `M`. -/
def Good (M : Tm) (w : ℕ) : Prop :=
  ((nfb (pf w).2.1 = true ∧ Valid ConvRule (pf w).2.2) ∧ ((pf w).1, (pf w).2.1) ∈ (pf w).2.2) ∧
    ∃ j ∈ List.range (code M + 1), lmo^[j] (pf w).1 = M

open Classical in
/-- The least good number, or `code M + 1`. -/
noncomputable def idx (M : Tm) : ℕ :=
  (List.range (code M + 1)).findIdx fun w => decide (Good M w)

/-- Jumps to the normal form if it finds one, and otherwise makes a leftmost outermost step. -/
noncomputable def jump (M : Tm) : Tm :=
  if nfb M = true then M else if idx M < code M + 1 then (pf (idx M)).2.1 else lmo M

theorem conv_lmo (t : Tm) (n : ℕ) : Conv t (lmo^[n] t) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases h : nfb (lmo^[n] t) with _ | _
    · exact ih.trans (.red (lmo_nstep h).red)
    · suffices ∀ s, nfb s = true → lmo s = s by rw [this _ h]; exact ih
      intro s hs
      induction s with
      | app f g ihf ihg =>
        obtain ⟨h₁, h₂, h₃⟩ := nfb_app.1 hs
        rw [lmo, ite_eq_right h₃, ite_eq_left h₁, ihg h₂]
      | _ => rfl

theorem Good.spec {M : Tm} {w : ℕ} (h : Good M w) : Normal (pf w).2.1 ∧ Conv M (pf w).2.1 := by
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, j, -, hj⟩ := h
  refine ⟨normal_of_nfb h₁, ?_⟩
  have := conv_lmo (pf w).1 j
  rw [hj] at this
  exact this.symm.trans (Derives.sound ⟨_, h₂, h₃⟩)

theorem good_idx {M : Tm} (h : idx M < code M + 1) : Good M (idx M) := by
  classical
  have := List.findIdx_getElem (xs := List.range (code M + 1))
    (p := fun w => decide (Good M w)) (w := by simpa [idx] using h)
  simpa [idx] using this

theorem idx_lt {M : Tm} {w : ℕ} (h : Good M w) (hw : w ≤ code M) : idx M < code M + 1 := by
  classical
  have := List.findIdx_lt_length_of_exists (xs := List.range (code M + 1))
    (p := fun w => decide (Good M w)) ⟨w, List.mem_range.2 (by omega), by simpa using h⟩
  simpa [idx] using this

theorem reds_normal {M N : Tm} (h : Conv M N) (hN : Normal N) : Reds M N := by
  obtain ⟨d, h₁, h₂⟩ := common_reduct h
  rwa [hN.eq_of_reds h₂] at h₁

theorem jump_step {M : Tm} (h : ¬ Normal M) : TransGen Red M (jump M) := by
  rw [jump, ite_eq_right (by simp [nfb_eq_false h])]
  split_ifs with hi
  · obtain ⟨h₁, h₂⟩ := (good_idx hi).spec
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 (reds_normal h₂ h₁) with e | h'
    · exact absurd (e ▸ h₁) h
    · exact h'
  · exact .single (lmo_nstep (nfb_eq_false h)).red

theorem jump_normal {M : Tm} (h : Normal M) : jump M = M := by
  rw [jump, ite_eq_left (normal_iff.1 h)]

theorem jump_reaches {M N : Tm} (hMN : Reds M N) (hN : Normal N) : ∃ n : ℕ, jump^[n] M = N := by
  have fin : ∀ {n}, Conv M (jump^[n] M) → Normal (jump^[n] M) → ∃ n : ℕ, jump^[n] M = N :=
    fun {n} h h' => ⟨n, h'.eq_of_conv hN (h.symm.trans (reds_conv hMN))⟩
  by_contra hno
  have key : ∀ n, jump^[n] M = lmo^[n] M := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hc : Conv M (jump^[n] M) := ih ▸ conv_lmo M n
      have hn : ¬ Normal (jump^[n] M) := fun h => hno (fin hc h)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, jump,
        ite_eq_right (by simp [nfb_eq_false hn]), ite_eq_right fun hi => ?_]
      obtain ⟨h₁, h₂⟩ := (good_idx hi).spec
      have e : jump^[n + 1] M = (pf (idx (jump^[n] M))).2.1 := by
        rw [Function.iterate_succ_apply']
        conv_lhs => rw [jump, ite_eq_right (by simp [nfb_eq_false hn]), ite_eq_left hi]
      exact hno (fin (n := n + 1) (e ▸ hc.trans h₂) (e ▸ h₁))
  obtain ⟨d, hd, hm⟩ := Derives.of_conv (reds_conv hMN)
  let w := Encodable.encode ((M, N, d) : Pf)
  have hw : pf w = (M, N, d) := by simp [pf, w]
  rcases exists_large M w with ⟨n, -, h⟩ | ⟨n, hn, h⟩
  · exact hno (fin (n := n) (key n ▸ conv_lmo M n) (key n ▸ h))
  · have g : Good (lmo^[n] M) w := by
      refine ⟨?_, n, List.mem_range.2 (by omega), by rw [hw]⟩
      rw [hw]; exact ⟨⟨normal_iff.1 hN, hd⟩, hm⟩
    have hi := idx_lt g h
    have hs := (good_idx hi).spec
    have hn' : ¬ Normal (jump^[n] M) := fun h => hno (fin (key n ▸ conv_lmo M n) h)
    have e : jump^[n + 1] M = (pf (idx (lmo^[n] M))).2.1 := by
      rw [Function.iterate_succ_apply', jump, ite_eq_right (by simp [nfb_eq_false hn']), key n,
        ite_eq_left hi]
    exact hno (fin (n := n + 1) (e ▸ (conv_lmo M n).trans hs.2) (e ▸ hs.1))

/-! ### The jump is primitive recursive -/

section Primrec

attribute [local fun_prop] Primrec
attribute [local fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.fst Primrec.snd
  Primrec.pair Primrec.succ
attribute [local fun_prop] Cert.primrec_rtB

theorem primrec_lmo : Primrec lmo := by
  have hr : Primrec fun x : Unit × Tm × Tm × Tm × Tm =>
      decide (IsRedex x.2.1 x.2.2.1) :=
    primrec_isRedex.comp (by fun_prop :
      Primrec fun x : Unit × Tm × Tm × Tm × Tm => (x.2.1, x.2.2.1))
  have hc : Primrec fun x : Unit × Tm × Tm × Tm × Tm => contr x.2.1 x.2.2.1 :=
    Primrec.option_getD.comp (by fun_prop) (by fun_prop)
  have : Primrec₂ fun (_ : Unit) (t : Tm) => lmo t :=
    primrec_tmRec (p := fun _ t => t)
      (c := fun _ f g f' g' => if IsRedex f g then contr f g else
        if nfb f = true then .app f g' else .app f' g)
      (by fun_prop) (by fun_prop) (fun _ t => by cases t <;> rfl)
  exact this.comp (Primrec.const ()) Primrec.id

theorem primrec_pf : Primrec pf := Primrec.option_getD.comp Primrec.decode (Primrec.const _)

theorem primrecRel_good : PrimrecRel Good := by
  have hp : Primrec fun x : Tm × ℕ => pf x.2 := primrec_pf.comp Primrec.snd
  have hr : Primrec fun x : Tm × ℕ => List.range (code x.1 + 1) :=
    Primrec.list_range.comp (by fun_prop)
  have hi : Primrec fun x : (Tm × ℕ) × ℕ => lmo^[x.2] (pf x.1.2).1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.fst.comp (hp.comp Primrec.fst))
      (primrec_lmo.comp Primrec.snd).to₂
  have h₁ : Primrec fun x : Tm × ℕ => nfb (pf x.2).2.1 := by fun_prop
  have h₂ : Primrec fun x : Tm × ℕ => (pf x.2).2.2 := by fun_prop
  have h₃ : Primrec fun x : Tm × ℕ => ((pf x.2).1, (pf x.2).2.1) := by fun_prop
  unfold PrimrecRel Good
  refine .and (.and (.and (primrecPred_eq h₁ (Primrec.const _))
    ((primrecPred_valid primrecRel_convRule).comp h₂)) (primrecPred_mem h₂ h₃)) ?_
  exact primrecPred_exists hr (primrecPred_eq hi (by fun_prop))

theorem primrec_idx : Primrec idx := by
  classical
  exact Primrec.list_findIdx (Primrec.list_range.comp (by fun_prop)) primrecRel_good.decide

theorem primrec_jump : Primrec jump := by
  have := primrec_idx
  have := primrec_pf
  have := primrec_lmo
  unfold jump
  fun_prop

end Primrec

/-- **There is an effective normalizing strategy that makes one or more steps at a time.** -/
theorem manySteps : ∃ F : Tm → Tm, PrimitiveRecursive F ∧ (∀ M, Normal M → F M = M) ∧
    (∀ M, ¬ Normal M → TransGen Red M (F M)) ∧
    ∀ M N, Reds M N → Normal N → ∃ n : ℕ, F^[n] M = N :=
  ⟨jump, ⟨fun n => code (jump (uncode n)),
      primrec_code (primrec_jump.comp (primrec_uncode Primrec.id)), fun M => by
        simp only [uncode_code]⟩,
    fun _ h => jump_normal h, fun _ h => jump_step h, fun _ _ h h' => jump_reaches h h'⟩

end Strategy

end CLPair
