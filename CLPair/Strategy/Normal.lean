module

public import CLPair.Comparison.CommonReduct

/-!
# Normal forms are decidable

A term is normal iff it contains none of `I x`, `K x y`, `S x y z`, `D1(D x y)`, `D2(D x y)` and
`D(D1 x)(D2 x)`, with the same `x` twice (`normal_iff`). Convertible normal forms are equal
(`Normal.eq_of_conv`).
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

open Tm (mkPair mkFst mkSnd)

namespace Tm

variable {σ : Type*}

/-- Case analysis: atom or application. -/
def elim (t : Tm) (p : σ) (c : Tm → Tm → σ) : σ :=
  match t with
  | .app t u => c t u
  | _ => p

/-- Function part of an application. -/
def fn (t : Tm) : Tm := t.elim t fun s _ => s
/-- Argument part of an application. -/
def arg (t : Tm) : Tm := t.elim t fun _ u => u

@[simp] theorem fn_app (t u : Tm) : fn (.app t u) = t := rfl
@[simp] theorem arg_app (t u : Tm) : arg (.app t u) = u := rfl

/-- `t u` has the shape of a redex; for the pairing rule, with two identical components. -/
def IsRedex (t u : Tm) : Prop :=
  t = .I ∨ t = .app .K t.arg ∨ t = .app (.app .S t.fn.arg) t.arg ∨
    ((t = .D1 ∨ t = .D2) ∧ u = mkPair u.fn.arg u.arg) ∨
    (t = .app .D (mkFst t.arg.arg) ∧ u = mkSnd t.arg.arg)

instance (t u : Tm) : Decidable (IsRedex t u) := by unfold IsRedex; infer_instance

/-- No subterm has the shape of a redex. -/
def nfb : Tm → Bool
  | .app t u => nfb t && nfb u && !decide (IsRedex t u)
  | _ => true

theorem nfb_app {t u : Tm} :
    nfb (.app t u) = true ↔ nfb t = true ∧ nfb u = true ∧ ¬ IsRedex t u := by
  simp [nfb, and_assoc]

theorem isRedex_iff {t u : Tm} : IsRedex t u ↔ t = .I ∨ (∃ a, t = .app .K a) ∨
    (∃ a b, t = .app (.app .S a) b) ∨ (∃ a b, (t = .D1 ∨ t = .D2) ∧ u = mkPair a b) ∨
    ∃ s, t = .app .D (mkFst s) ∧ u = mkSnd s := by
  unfold IsRedex
  constructor
  · rintro (h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [.inl h, .inr (.inl ⟨_, h⟩), .inr (.inr (.inl ⟨_, _, h⟩)),
      .inr (.inr (.inr (.inl ⟨_, _, h, h'⟩))), .inr (.inr (.inr (.inr ⟨_, h, h'⟩)))]
  · rintro (rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, h, rfl⟩ | ⟨s, rfl, rfl⟩)
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)),
      .inr (.inr (.inr (.inl ⟨h, rfl⟩))), .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))]

end Tm

open Tm

theorem exists_red {t : Tm} (h : nfb t = false) : ∃ u, Red t u := by
  induction t with
  | app t u iht ihu =>
    rcases ht : nfb t with _ | _
    · obtain ⟨r, hr⟩ := iht ht
      exact ⟨_, .appL u hr⟩
    rcases hu : nfb u with _ | _
    · obtain ⟨r, hr⟩ := ihu hu
      exact ⟨_, .appR t hr⟩
    have hr : IsRedex t u := by simpa [nfb, ht, hu] using h
    rcases isRedex_iff.1 hr with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl | rfl, rfl⟩ |
      ⟨s, rfl, rfl⟩
    exacts [⟨_, .I _⟩, ⟨_, .K _ _⟩, ⟨_, .S _ _ _⟩, ⟨_, .fst _ _⟩, ⟨_, .snd _ _⟩,
      ⟨_, .spL (.refl s)⟩]
  | _ => exact absurd h (by simp [nfb])

theorem Normal.eq_of_reds {M N : Tm} (hM : Normal M) (h : Reds M N) : N = M := by
  rcases h.cases_head with h | ⟨Q, hQ, _⟩
  exacts [h.symm, absurd ⟨Q, hQ⟩ hM]

theorem Normal.of_appL {t u : Tm} (h : Normal (.app t u)) : Normal t :=
  fun ⟨_, hr⟩ => h ⟨_, .appL u hr⟩

theorem Normal.of_appR {t u : Tm} (h : Normal (.app t u)) : Normal u :=
  fun ⟨_, hr⟩ => h ⟨_, .appR t hr⟩

/-- Convertible normal forms are equal. -/
theorem Normal.eq_of_conv {M N : Tm} (hM : Normal M) (hN : Normal N) (h : Conv M N) : M = N := by
  obtain ⟨d, hd, hd'⟩ := common_reduct h
  exact (hM.eq_of_reds hd).symm.trans (hN.eq_of_reds hd')

theorem normal_of_nfb {t : Tm} (h : nfb t = true) : Normal t := by
  induction t with
  | app t u iht ihu =>
    obtain ⟨h₁, h₂, h₃⟩ := nfb_app.1 h
    have key : ∀ {X Y : Tm}, t = .app .D (mkFst X) → u = mkSnd Y → ¬ Conv X Y := by
      rintro X Y rfl rfl hc
      have := (iht h₁).of_appR.of_appR.eq_of_conv (ihu h₂).of_appR hc
      exact h₃ (isRedex_iff.2 (.inr (.inr (.inr (.inr ⟨X, rfl, by rw [this]⟩)))))
    rintro ⟨r, hr⟩
    cases hr with
    | I => exact h₃ (isRedex_iff.2 (.inl rfl))
    | K => exact h₃ (isRedex_iff.2 (.inr (.inl ⟨_, rfl⟩)))
    | S => exact h₃ (isRedex_iff.2 (.inr (.inr (.inl ⟨_, _, rfl⟩))))
    | fst => exact h₃ (isRedex_iff.2 (.inr (.inr (.inr (.inl ⟨_, _, .inl rfl, rfl⟩)))))
    | snd => exact h₃ (isRedex_iff.2 (.inr (.inr (.inr (.inl ⟨_, _, .inr rfl, rfl⟩)))))
    | spL hc => exact key rfl rfl hc
    | spR hc => exact key rfl rfl hc
    | appL _ hr => exact iht h₁ ⟨_, hr⟩
    | appR _ hr => exact ihu h₂ ⟨_, hr⟩
  | _ => rintro ⟨r, hr⟩; cases hr

theorem normal_iff {t : Tm} : Normal t ↔ nfb t = true := by
  refine ⟨fun h => ?_, normal_of_nfb⟩
  by_contra h'
  exact h (exists_red (by simpa using h'))

end CLPair
