module

public import CLPair.Comparison.Invariance

/-!
# Finite indices, the weight, and lifting

* `wt`: a weight that decreases with every strict step. A projection does not count.
* `Cmp.lift`: a comparison holds with large enough finite indices.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

open Relation (ReflTransGen)

namespace Idx

/-- The weight of an application with index `n`. -/
def wf : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => a + b + 1
  | n + 1, a, b => wf n (wf n a b) (wf n a b) + 1

theorem wf_mono (n : ℕ) : ∀ {a a' b b' : ℕ}, a ≤ a' → b ≤ b' → wf n a b ≤ wf n a' b' := by
  induction n with
  | zero => intro a a' b b' h h'; simp only [wf]; omega
  | succ n ih =>
    intro a a' b b' h h'
    exact Nat.succ_le_succ (ih (ih h h') (ih h h'))

theorem wf_lt (n : ℕ) : ∀ {a a' b b' : ℕ}, a ≤ a' → b ≤ b' → a < a' ∨ b < b' →
    wf n a b < wf n a' b' := by
  induction n with
  | zero => intro a a' b b' h h' _; simp only [wf]; omega
  | succ n ih =>
    intro a a' b b' h h' s
    have := ih h h' s
    exact Nat.succ_lt_succ (ih this.le this.le (.inl this))

theorem lt_wf (n : ℕ) : ∀ a b : ℕ, a < wf n a b ∧ b < wf n a b := by
  induction n with
  | zero => intro a b; simp only [wf]; omega
  | succ n ih =>
    intro a b
    have h := ih a b
    have h' := (ih (wf n a b) (wf n a b)).1
    simp only [wf]
    omega

/-- The rule of `S` decreases the weight. -/
theorem wf_S (k p q z a b c : ℕ) :
    wf k (wf k a c) (wf k b c) < wf (k + 1) (wf p (wf q z a) b) c := by
  have h₁ := (lt_wf q z a).2
  have h₂ := lt_wf p (wf q z a) b
  exact Nat.lt_succ_of_le (wf_mono k (wf_mono k (by omega) le_rfl) (wf_mono k (by omega) le_rfl))

open T

/-- A projection. -/
def isPi : T → Prop
  | .c (.prj _) => True
  | _ => False

open Classical in
/-- The weight. -/
noncomputable def wt : T → ℕ
  | .c _ => 0
  | .a p t u => if isPi t then wt u else wf (p.getD 0) (wt t) (wt u)

/-- The number of nodes. -/
def size : T → ℕ
  | .c _ => 0
  | .a _ t u => size t + size u + 1

/-- The indices that count are finite. -/
def Fin : T → Prop
  | .c _ => True
  | .a p t u => (isPi t ∨ p ≠ none) ∧ Fin t ∧ Fin u

theorem isPi.wt {t : T} (h : isPi t) : wt t = 0 := by
  cases t with
  | c => rfl
  | a => exact h.elim

theorem wt_pi (p) (i : Bool) (t : T) : wt (.a p (pi i) t) = wt t := by simp [wt, isPi]

theorem wt_app {p} {t u : T} (h : ¬ isPi t) : wt (.a p t u) = wf (p.getD 0) (wt t) (wt u) := by
  simp [wt, h]

theorem wt_le {p} {t u : T} : wt (.a p t u) ≤ wf (p.getD 0) (wt t) (wt u) := by
  by_cases h : isPi t
  · simp only [wt, h, ite_true]; exact (lt_wf _ _ _).2.le
  · exact (wt_app h).le

theorem wt_left {p} {t u : T} : wt t ≤ wt (.a p t u) := by
  by_cases h : isPi t
  · rw [h.wt]; exact Nat.zero_le _
  · rw [wt_app h]; exact (lt_wf _ _ _).1.le

theorem wt_right {p} {t u : T} : wt u ≤ wt (.a p t u) := by
  by_cases h : isPi t
  · simp [wt, h]
  · rw [wt_app h]; exact (lt_wf _ _ _).2.le

theorem wt_pair {q₁ q₂} {x y : T} : wt x < wt (pr q₁ q₂ x y) ∧ wt y < wt (pr q₁ q₂ x y) := by
  rw [wt_app (p := q₁) (t := .a q₂ (.c .D) x) id, wt_app (p := q₂) (t := .c .D) id]
  exact ⟨(lt_wf _ _ _).2.trans (lt_wf _ _ _).1, (lt_wf _ _ _).2⟩

theorem not_isPi {t t' : T} (h : R false t t') : ¬ isPi t := by
  intro k
  cases t with
  | c => exact not_c h
  | a => exact k

/-- **A strict step decreases the weight.** -/
theorem R.wt {b : Bool} {x y : T} (h : R b x y) : b = false → Fin x → Fin y ∧ wt y < wt x := by
  induction h with
  | I t => exact fun _ h => ⟨h.2.2, by rw [wt_app id]; exact (lt_wf _ _ _).2⟩
  | K t u =>
    refine fun _ h => ⟨h.2.1.2.2, ?_⟩
    rw [wt_app id, wt_app id]
    exact (lt_wf _ _ _).2.trans (lt_wf _ _ _).1
  | S t u v d =>
    intro _ h
    cases d with
    | inf => exact absurd rfl (h.1.resolve_left id)
    | fin n =>
      obtain ⟨-, ⟨-, ⟨-, -, ht⟩, hu⟩, hv⟩ := h
      refine ⟨⟨.inr nofun, ⟨.inr nofun, ht, hv⟩, .inr nofun, hu, hv⟩, ?_⟩
      rw [wt_app (t := .a _ (.a _ (.c .S) t) u) id, wt_app (t := .a _ (.c .S) t) id,
        wt_app (t := .c .S) id]
      exact (wt_le.trans (wf_mono _ wt_le wt_le)).trans_lt (wf_S _ _ _ _ _ _ _)
  | proj i x y =>
    intro _ h
    rw [wt_pi]
    cases i
    exacts [⟨h.2.2.2.1.2.2, wt_pair.1⟩, ⟨h.2.2.2.2, wt_pair.2⟩]
  | appL p G s ih =>
    intro _ h
    obtain ⟨h₁, h₂⟩ := ih rfl h.2.1
    have n := not_isPi s
    refine ⟨⟨.inr (h.1.resolve_left n), h₁, h.2.2⟩, ?_⟩
    rw [wt_app n]
    exact wt_le.trans_lt (wf_lt _ h₂.le le_rfl (.inl h₂))
  | arg p i _ _ ih =>
    intro _ h
    obtain ⟨h₁, h₂⟩ := ih rfl h.2.2
    rw [wt_pi, wt_pi]
    exact ⟨⟨.inl trivial, trivial, h₁⟩, h₂⟩
  | left q₁ q₂ v _ ih =>
    intro _ h
    obtain ⟨h₁, h₂⟩ := ih rfl h.2.1.2.2
    refine ⟨⟨h.1, ⟨h.2.1.1, trivial, h₁⟩, h.2.2⟩, ?_⟩
    simp only [wt_app (t := .a _ (.c .D) _) id, wt_app (t := .c .D) id]
    have := wf_lt (q₂.getD 0) (le_refl (Idx.wt (.c .D))) h₂.le (.inr h₂)
    exact wf_lt _ this.le le_rfl (.inl this)
  | col => exact fun _ h => ⟨h.2.1.2.2.2.2, wt_right.trans_lt wt_pair.1⟩
  | refl => exact nofun
  | head => exact nofun

theorem Hs.wt {x y : T} (h : Hs x y) (f : Fin x) : Fin y ∧ wt y ≤ wt x := by
  induction h with
  | refl => exact ⟨f, le_rfl⟩
  | tail _ s ih =>
    obtain ⟨h₁, h₂⟩ := s.1.wt rfl ih.1
    exact ⟨h₁, h₂.le.trans ih.2⟩

/-! ### Changing the indices -/

/-- The same term with other indices. -/
inductive Sk : T → T → Prop where
  | c (k : Con) : Sk (.c k) (.c k)
  | a (p q) {t t' u u' : T} : Sk t t' → Sk u u' → Sk (.a p t u) (.a q t' u')

theorem Sk.er {x y : T} (h : Sk x y) : x.er = y.er := by
  induction h with
  | c => rfl
  | a _ _ _ _ ih₁ ih₂ => simp only [T.er, ih₁, ih₂]

theorem Sk.symm {x y : T} (h : Sk x y) : Sk y x := by
  induction h with
  | c => exact .c _
  | a _ _ _ _ ih₁ ih₂ => exact .a _ _ ih₁ ih₂

theorem Sk.np {x y : T} (h : Sk x y) (n : NP x) : NP y := by
  rintro _ _ _ _ rfl
  cases h with | a _ _ h _ => cases h with | a _ _ h _ => cases h; exact n _ _ _ _ rfl

theorem Sk.fn {x y : T} (h : Sk x y) (n : Fn x) : Fn y := by
  cases n with
  | K₁ | S₁ | D₁ => cases h with | a _ _ h _ => cases h; constructor
  | S₂ => cases h with | a _ _ h _ => cases h with | a _ _ h _ => cases h; constructor
  | _ => cases h; constructor

theorem Sk.tw {v : List Bool} {F x y : T} (h : Tw v F x) (s : Sk x y) : ∃ F', Tw v F' y := by
  induction h generalizing y with
  | nil h => exact ⟨_, .nil (s.fn h)⟩
  | cons p i _ ih =>
    cases s with | a _ _ s s' =>
    cases s
    obtain ⟨F', h⟩ := ih s'
    exact ⟨F', .cons _ _ h⟩

theorem Sk.cv {x y x' y' : T} (h : Sk x x') (h' : Sk y y') (c : Cv x y) : Cv x' y' := by
  unfold Cv at *; rwa [← h.er, ← h'.er]

/-- Every index is at least `k`. -/
def Good (k : ℕ) : T → Prop
  | .c _ => True
  | .a p t u => (∀ j, p = some j → k ≤ j) ∧ Good k t ∧ Good k u

theorem Good.mono {k l : ℕ} (h : l ≤ k) : ∀ {t : T}, Good k t → Good l t
  | .c _, _ => trivial
  | .a _ _ _, g => ⟨fun j e => h.trans (g.1 j e), g.2.1.mono h, g.2.2.mono h⟩

theorem Dn.good {k : ℕ} {q : Option ℕ} (h : ∀ j, q = some j → k + 1 ≤ j) :
    ∃ q', Dn q q' ∧ ∀ j, q' = some j → k ≤ j := by
  match q with
  | none => exact ⟨none, .inf, nofun⟩
  | some 0 => exact absurd (h 0 rfl) (by omega)
  | some (n + 1) =>
    exact ⟨some n, .fin n, fun j e => by cases e; exact Nat.le_of_succ_le_succ (h _ rfl)⟩

/-- **A step with large enough indices.** -/
theorem R.lift {b : Bool} {x x₁ : T} (h : R b x x₁) : ∃ l, ∀ k y, Sk x y → Good (k + l) y →
    ∃ y₁, R b y y₁ ∧ Sk x₁ y₁ ∧ Good k y₁ := by
  induction h with
  | I t d =>
    refine ⟨1, fun k y s g => ?_⟩
    cases s with | a _ _ s s' =>
    cases s
    obtain ⟨_, d, -⟩ := Dn.good g.1
    exact ⟨_, .I _ d, s', g.2.2.mono (Nat.le_add_right _ _)⟩
  | K t u d =>
    refine ⟨1, fun k y s g => ?_⟩
    cases s with | a _ _ s s' => cases s with | a _ _ s s'' =>
    cases s
    obtain ⟨_, d, -⟩ := Dn.good g.1
    exact ⟨_, .K _ _ d, s'', g.2.1.2.2.mono (Nat.le_add_right _ _)⟩
  | S t u v d =>
    refine ⟨1, fun k y s g => ?_⟩
    cases s with | a _ _ s s₁ => cases s with | a _ _ s s₂ => cases s with | a _ _ s s₃ =>
    cases s
    obtain ⟨_, d, gd⟩ := Dn.good g.1
    have g₁ := g.2.2.mono (Nat.le_add_right k 1)
    have g₂ := g.2.1.2.2.mono (Nat.le_add_right k 1)
    have g₃ := g.2.1.2.1.2.2.mono (Nat.le_add_right k 1)
    exact ⟨_, .S _ _ _ d, .a _ _ (.a _ _ s₃ s₁) (.a _ _ s₂ s₁), gd, ⟨gd, g₃, g₁⟩, gd, g₂, g₁⟩
  | proj i =>
    refine ⟨0, fun k y s g => ?_⟩
    cases s with | a _ _ s s₁ => cases s with | c =>
    cases s₁ with | a _ _ s s₂ => cases s with | a _ _ s s₁ =>
    cases s
    refine ⟨_, .proj _ _ _, ?_⟩
    cases i
    exacts [⟨s₁, g.2.2.2.1.2.2⟩, ⟨s₂, g.2.2.2.2⟩]
  | appL p G _ ih =>
    obtain ⟨l, ih⟩ := ih
    refine ⟨l, fun k y s g => ?_⟩
    cases s with | a _ _ s s' =>
    obtain ⟨y₁, r, s, g'⟩ := ih k _ s g.2.1
    exact ⟨_, .appL _ _ r, .a _ _ s s', (g.mono (Nat.le_add_right _ _)).1, g',
      g.2.2.mono (Nat.le_add_right _ _)⟩
  | arg p i n _ ih =>
    obtain ⟨l, ih⟩ := ih
    refine ⟨l, fun k y s g => ?_⟩
    cases s with | a _ _ s s' =>
    cases s
    obtain ⟨y₁, r, s, g'⟩ := ih k _ s' g.2.2
    exact ⟨_, .arg _ _ (s'.np n) r, .a _ _ (.c _) s, (g.mono (Nat.le_add_right _ _)).1, trivial, g'⟩
  | left q₁ q₂ v _ ih =>
    obtain ⟨l, ih⟩ := ih
    refine ⟨l, fun k y s g => ?_⟩
    cases s with | a _ _ s s' => cases s with | a _ _ s s'' =>
    cases s
    obtain ⟨y₁, r, s, g'⟩ := ih k _ s'' g.2.1.2.2
    have g := g.mono (Nat.le_add_right k l)
    exact ⟨_, .left _ _ _ r, .a _ _ (.a _ _ (.c _) s) s', g.1, ⟨g.2.1.1, trivial, g'⟩, g.2.2⟩
  | col h h' _ e ih =>
    obtain ⟨l, ih⟩ := ih
    refine ⟨l, fun k y s g => ?_⟩
    cases s with | a _ _ s s' => cases s with | a _ _ s s'' => cases s'' with | a _ _ t t' =>
    cases s; cases t
    obtain ⟨y₁, r, s, -⟩ := ih k _ s' g.2.2
    cases s with | a _ _ s s₂ =>
    cases s
    obtain ⟨_, h⟩ := t'.tw h
    obtain ⟨_, h'⟩ := s₂.tw h'
    exact ⟨_, .col h h' r (t'.cv s₂ e), t', g.2.1.2.2.2.2.mono (Nat.le_add_right _ _)⟩
  | refl t => exact ⟨0, fun k y s g => ⟨y, .refl _, s, g⟩⟩
  | head _ _ ih₁ ih₂ =>
    obtain ⟨l₁, ih₁⟩ := ih₁
    obtain ⟨l₂, ih₂⟩ := ih₂
    refine ⟨l₂ + l₁, fun k y s g => ?_⟩
    obtain ⟨y₁, r₁, s, g⟩ := ih₁ (k + l₂) y s (by rwa [Nat.add_assoc])
    obtain ⟨y₂, r₂, s, g⟩ := ih₂ k y₁ s g
    exact ⟨y₂, .head r₁ r₂, s, g⟩

theorem Hs.lift {x x₁ : T} (h : Hs x x₁) : ∃ l, ∀ k y, Sk x y → Good (k + l) y →
    ∃ y₁, Hs y y₁ ∧ Sk x₁ y₁ ∧ Good k y₁ := by
  induction h with
  | refl => exact ⟨0, fun k y s g => ⟨y, .refl, s, g⟩⟩
  | tail _ h ih =>
    obtain ⟨l₁, ih⟩ := ih
    obtain ⟨l₂, h'⟩ := h.1.lift
    refine ⟨l₂ + l₁, fun k y s g => ?_⟩
    obtain ⟨y₁, r₁, s, g⟩ := ih (k + l₂) y s (by rwa [Nat.add_assoc])
    obtain ⟨y₂, r₂, s', g⟩ := h' k y₁ s g
    exact ⟨y₂, r₁.tail ⟨r₂, s.np h.2⟩, s', g⟩

theorem Inf.good {x : T} (h : Inf x) (k : ℕ) : Good k x := by
  induction x with
  | c => trivial
  | a p t u ih₁ ih₂ => exact ⟨fun j e => absurd (h.1.symm.trans e) nofun, ih₁ h.2.1, ih₂ h.2.2⟩

/-- With other indices, a term does not reach new pairs. -/
theorem NoP.sk {x y : T} (h : NoP x) (i : Inf x) (s : Sk x y) : NoP y := by
  intro _ _ _ _ r
  obtain ⟨l, H⟩ := Hs.lift r
  obtain ⟨z, r, s, -⟩ := H 0 x s.symm (i.good _)
  cases s with | a _ _ s _ => cases s with | a _ _ s _ => cases s; exact h _ _ _ _ r

/-- **Lifting.** -/
theorem Cmp.lift {n : ℕ} {X M : T} (h : Cmp n X M) :
    Inf M → ∃ k, ∀ N, Sk M N → Good k N → Cm X N := by
  induction h with
  | «at» r t =>
    intro _
    obtain ⟨l, H⟩ := t.lift
    refine ⟨0 + l, fun N s g => ?_⟩
    obtain ⟨_, t, s, -⟩ := H _ N s g
    cases s; exact ⟨_, .at r t⟩
  | ap r t _ _ ih₁ ih₂ =>
    intro i
    have i := t.inf i
    obtain ⟨l, H⟩ := t.lift
    obtain ⟨k₁, ih₁⟩ := ih₁ i.2.1
    obtain ⟨k₂, ih₂⟩ := ih₂ i.2.2
    refine ⟨max k₁ k₂ + l, fun N s g => ?_⟩
    obtain ⟨_, t, s, g⟩ := H _ N s g
    cases s with | a _ _ s s' =>
    obtain ⟨_, a⟩ := ih₁ _ s (g.2.1.mono (le_max_left _ _))
    obtain ⟨_, b⟩ := ih₂ _ s' (g.2.2.mono (le_max_right _ _))
    exact ⟨_, .ap r t a b⟩
  | pp r t _ _ ih₁ ih₂ =>
    intro i
    have i := t.inf i
    obtain ⟨l, H⟩ := t.lift
    obtain ⟨k₁, ih₁⟩ := ih₁ i.2.1.2.2
    obtain ⟨k₂, ih₂⟩ := ih₂ i.2.2
    refine ⟨max k₁ k₂ + l, fun N s g => ?_⟩
    obtain ⟨_, t, s, g⟩ := H _ N s g
    cases s with | a _ _ s s' => cases s with | a _ _ s s'' =>
    cases s
    exact .pp r t (ih₁ _ s'' (g.2.1.2.2.mono (le_max_left _ _)))
      (ih₂ _ s' (g.2.2.mono (le_max_right _ _)))
  | np r t _ _ ih₁ ih₂ =>
    intro i
    have i := t.inf i
    obtain ⟨l, H⟩ := t.lift
    obtain ⟨k₁, ih₁⟩ := ih₁ i.2.1.2.2
    obtain ⟨k₂, ih₂⟩ := ih₂ i.2.2
    refine ⟨max k₁ k₂ + l, fun N s g => ?_⟩
    obtain ⟨_, t, s, g⟩ := H _ N s g
    cases s with | a _ _ s s' => cases s with | a _ _ s s'' =>
    cases s
    exact .np r t (ih₁ _ s'' (g.2.1.2.2.mono (le_max_left _ _)))
      (ih₂ _ s' (g.2.2.mono (le_max_right _ _)))
  | pn r t _ _ ih₁ ih₂ =>
    intro i
    obtain ⟨k₁, ih₁⟩ := ih₁ (i.pj _)
    obtain ⟨k₂, ih₂⟩ := ih₂ (i.pj _)
    refine ⟨max k₁ k₂, fun N s g => .pn r (t.sk i s) ?_ ?_⟩
    · exact ih₁ _ (.a _ _ (.c _) s) ⟨nofun, trivial, g.mono (le_max_left _ _)⟩
    · exact ih₂ _ (.a _ _ (.c _) s) ⟨nofun, trivial, g.mono (le_max_right _ _)⟩

/-! ### The term with the same index everywhere -/

/-- The term with the index `p` everywhere. -/
def mk (p : Option ℕ) : Tm → T
  | .fvar x => .c (.fvar x)
  | .I => .c .I
  | .K => .c .K
  | .S => .c .S
  | .D => .c .D
  | .D1 => .c (.prj false)
  | .D2 => .c (.prj true)
  | .app t u => .a p (mk p t) (mk p u)

theorem er_mk (p) (t : Tm) : (mk p t).er = t := by
  induction t with
  | app t u ih₁ ih₂ => simp only [mk, T.er, ih₁, ih₂]
  | _ => rfl

theorem inf_mk (t : Tm) : Inf (mk none t) := by
  induction t with
  | app t u ih₁ ih₂ => exact ⟨rfl, ih₁, ih₂⟩
  | _ => trivial

theorem fin_mk (k : ℕ) (t : Tm) : Fin (mk (some k) t) := by
  induction t with
  | app t u ih₁ ih₂ => exact ⟨.inr nofun, ih₁, ih₂⟩
  | _ => trivial

theorem good_mk (k : ℕ) (t : Tm) : Good k (mk (some k) t) := by
  induction t with
  | app t u ih₁ ih₂ => exact ⟨fun j e => by cases e; exact le_rfl, ih₁, ih₂⟩
  | _ => trivial

theorem sk_mk (p q) (t : Tm) : Sk (mk p t) (mk q t) := by
  induction t with
  | app t u ih₁ ih₂ => exact .a _ _ ih₁ ih₂
  | _ => exact .c _

end Idx

end CLPair
