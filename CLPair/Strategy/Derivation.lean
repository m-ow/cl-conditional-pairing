module

public import CLPair.Strategy.Coding

/-!
# Derivations of conversions

A system of rules on facts of type `β` is a relation `R l a`: "`a` follows by one rule from facts
in `l`". A derivation is a list in which every fact follows from the later ones. A fact `(M, N)` of
`ConvRule` means that `M` and `N` are convertible. The derivations are correct (`Derives.sound`) and
complete (`Derives.of_conv`), and checking them is primitive recursive.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

open Tm

section Derivation

variable {β : Type*}

/-- Every fact of the list follows by a rule from facts further down the list. -/
def Valid (R : List β → β → Prop) : List β → Prop
  | [] => True
  | a :: d => R d a ∧ Valid R d

/-- `a` has a derivation. -/
def Derivable (R : List β → β → Prop) (a : β) : Prop := ∃ d, Valid R d ∧ a ∈ d

/-- Adding hypotheses preserves the applicability of the rules. -/
def Mono (R : List β → β → Prop) : Prop := ∀ l l' a, l ⊆ l' → R l a → R l' a

variable {R : List β → β → Prop}

theorem Valid.append (hR : Mono R) {d d' : List β} (h : Valid R d) (h' : Valid R d') :
    Valid R (d ++ d') := by
  induction d with
  | nil => exact h'
  | cons a d ih => exact ⟨hR _ _ _ (List.subset_append_left _ _) h.1, ih h.2⟩

/-- Finitely many derivable facts have a common derivation. -/
theorem exists_valid (hR : Mono R) {l : List β} (h : ∀ a ∈ l, Derivable R a) :
    ∃ d, Valid R d ∧ l ⊆ d := by
  induction l with
  | nil => exact ⟨[], trivial, List.nil_subset _⟩
  | cons a l ih =>
    obtain ⟨d, hd, had⟩ := h a List.mem_cons_self
    obtain ⟨d', hd', hld'⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨d ++ d', hd.append hR hd', List.cons_subset.2 ⟨List.mem_append_left _ had, ?_⟩⟩
    exact fun b hb => List.mem_append_right _ (hld' hb)

theorem Derivable.rule (hR : Mono R) {l : List β} {a : β} (h : ∀ a ∈ l, Derivable R a)
    (ha : R l a) : Derivable R a := by
  obtain ⟨d, hd, hld⟩ := exists_valid hR h
  exact ⟨a :: d, ⟨hR _ _ _ hld ha, hd⟩, List.mem_cons_self⟩

/-- Soundness: a property preserved by the rules holds of every derived fact. -/
theorem Valid.sound {T : β → Prop} (hT : ∀ l a, (∀ b ∈ l, T b) → R l a → T a) {d : List β}
    (h : Valid R d) : ∀ a ∈ d, T a := by
  induction d with
  | nil => simp
  | cons a d ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [hT _ _ (ih h.2) h.1, ih h.2 b hb]

theorem primrecPred_valid [Primcodable β] (hR : PrimrecRel R) : PrimrecPred (Valid R) := by
  classical
  have : Primrec fun d : List β =>
      List.rec (motive := fun _ => Bool) true (fun a d ih => decide (R d a) && ih) d := by
    refine Primrec.list_rec (h := fun _ x => decide (R x.2.1 x.1) && x.2.2)
      Primrec.id (Primrec.const true) ?_
    exact Primrec.and.comp (hR.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine Primrec.primrecPred (this.of_eq fun d => ?_)
  induction d with
  | nil => exact (decide_eq_true (p := Valid R []) trivial).symm
  | cons a d ih =>
    simp only [ih]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff]
    rfl

end Derivation

attribute [local fun_prop] Primrec
attribute [local fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.fst Primrec.snd
  Primrec.pair

/-! ### The rules for the conversion -/

/-- The rules for the conversion. -/
def ConvRule (l : List (Tm × Tm)) (a : Tm × Tm) : Prop :=
  a.1 = a.2 ∨
  (∃ f ∈ l, f.1 = a.1 ∧ (f.2, a.2) ∈ l) ∨
  ((a.1 = .app a.1.fn a.1.arg ∧ a.2 = .app a.2.fn a.2.arg) ∧
    (a.1.fn, a.2.fn) ∈ l ∧ (a.1.arg, a.2.arg) ∈ l) ∨
  a.1 = .app .I a.2 ∨
  a.1 = .app (.app .K a.2) a.1.arg ∨
  (a.1 = .app (.app (.app .S a.1.fn.fn.arg) a.1.fn.arg) a.1.arg ∧
    a.2 = .app (.app a.1.fn.fn.arg a.1.arg) (.app a.1.fn.arg a.1.arg)) ∨
  a.1 = mkFst (mkPair a.2 a.1.arg.arg) ∨
  a.1 = mkSnd (mkPair a.1.arg.fn.arg a.2) ∨
  a.1 = mkPair (mkFst a.2) (mkSnd a.2) ∨
  (a.2, a.1) ∈ l

theorem convRule_mono : Mono ConvRule := by
  intro l l' a h ha
  unfold ConvRule at ha ⊢
  refine ha.imp_right (.imp ?_ (.imp ?_ (.imp_right (.imp_right (.imp_right (.imp_right
    (.imp_right (.imp_right fun h₁ => h h₁))))))))
  · exact fun ⟨f, hf, h₁, h₂⟩ => ⟨f, h hf, h₁, h h₂⟩
  · exact fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h h₂, h h₃⟩

theorem convRule_sound (l : List (Tm × Tm)) (a : Tm × Tm) (hl : ∀ f ∈ l, Conv f.1 f.2)
    (ha : ConvRule l a) : Conv a.1 a.2 := by
  obtain ⟨M, N⟩ := a
  unfold ConvRule at ha
  simp only at ha ⊢
  rcases ha with rfl | ⟨⟨M', P⟩, hf, h₁, h₃⟩ | ⟨⟨h₁, h₁'⟩, h₂, h₃⟩ | h₁ | h₁ | ⟨h₁, h₂⟩ | h₁ | h₁ |
    h₁ | h₃
  · exact .refl _
  · simp only at h₁
    subst h₁
    exact (hl _ hf).trans (hl _ h₃)
  · rw [h₁, h₁']
    exact conv_app (hl _ h₂) (hl _ h₃)
  · rw [h₁]; exact .red (.I _)
  · rw [h₁]; exact .red (.K _ _)
  · rw [h₁, h₂]; exact .red (.S _ _ _)
  · rw [h₁]; exact .red (.fst _ _)
  · rw [h₁]; exact .red (.snd _ _)
  · rw [h₁]; exact .sp _
  · exact (hl _ h₃).symm

/-- `M = N` has a derivation. -/
abbrev Derives (M N : Tm) : Prop := Derivable ConvRule (M, N)

namespace Derives

variable {M N P : Tm}

theorem sound (h : Derives M N) : Conv M N := by
  obtain ⟨d, hd, ha⟩ := h
  exact hd.sound (T := fun f => Conv f.1 f.2) convRule_sound _ ha

theorem of_rule {l : List (Tm × Tm)} {a : Tm × Tm}
    (h : ∀ f ∈ l, Derivable ConvRule f) (ha : ConvRule l a) : Derives a.1 a.2 :=
  Derivable.rule convRule_mono h ha

theorem of_conv (h : Conv M N) : Derives M N := by
  have refl : ∀ t, Derives t t := fun t => of_rule (l := []) (a := (t, t)) (by simp) (.inl rfl)
  have app : ∀ {t t' u u' : Tm}, Derives t t' → Derives u u' → Derives (.app t u) (.app t' u') :=
    fun {t t' u u'} h h' => of_rule (l := [(t, t'), (u, u')]) (a := (.app t u, .app t' u'))
      (by simp [h, h']) (.inr (.inr (.inl ⟨⟨rfl, rfl⟩, by simp, by simp⟩)))
  induction h using Conv.closure_induction with
  | I t => exact of_rule (l := []) (a := (_, t)) (by simp) (.inr (.inr (.inr (.inl rfl))))
  | K t u => exact of_rule (l := []) (a := (_, t)) (by simp) (.inr (.inr (.inr (.inr (.inl rfl)))))
  | S t u v =>
    exact of_rule (l := []) (a := (.app (.app (.app .S t) u) v, .app (.app t v) (.app u v)))
      (by simp) (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
  | fst t u =>
    exact of_rule (l := []) (a := (mkFst (mkPair t u), t)) (by simp)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  | snd t u =>
    exact of_rule (l := []) (a := (mkSnd (mkPair t u), u)) (by simp)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  | sp t =>
    exact of_rule (l := []) (a := (_, t)) (by simp)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  | appL _ _ ih => exact app ih (refl _)
  | appR _ _ ih => exact app (refl _) ih
  | refl t => exact refl t
  | @symm M N _ ih =>
    exact of_rule (l := [(M, N)]) (a := (N, M)) (by simp [ih])
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by simp))))))))))
  | @trans M N P _ _ ih ih' =>
    exact of_rule (l := [(M, N), (N, P)]) (a := (M, P)) (by simp [ih, ih'])
      (.inr (.inl ⟨(M, N), by simp, rfl, by simp⟩))

end Derives

theorem primrecRel_convRule : PrimrecRel ConvRule := by
  unfold PrimrecRel ConvRule
  primrec_pred

end CLPair
