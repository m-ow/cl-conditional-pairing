module

public import CLPair.Comparison.Weight

/-!
# The comparison is the conversion, and gives a common reduct

* `Cmp.trans_fin`: transitivity through a term with finite indices.
* `cm_of_conv`: the conversion is contained in the comparison.
* `Cmp.strip`: removing projections. `Cmp.join`: a common reduct.
* `common_reduct`: convertible terms have a common reduct.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

open Relation (ReflTransGen)

namespace Idx

open T

/-- Induction on the weight, the cost and the size. -/
theorem meas {P : T → ℕ → Prop} (H : ∀ N n, (∀ N' n', (wt N' < wt N ∨ wt N' ≤ wt N ∧
    (n' < n ∨ n' ≤ n ∧ size N' < size N)) → P N' n') → P N n) (N : T) (n : ℕ) : P N n := by
  suffices ∀ w c s N n, wt N ≤ w → n ≤ c → size N ≤ s → P N n from
    this _ _ _ N n le_rfl le_rfl le_rfl
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih₁ =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih₂ =>
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih₃ =>
  intro N n hw hc hs
  refine H N n fun N' n' h => ?_
  rcases h with h | ⟨h, h' | ⟨h', h''⟩⟩
  · exact ih₁ (wt N') (by omega) _ _ N' n' le_rfl le_rfl le_rfl
  · exact ih₂ n' (by omega) _ N' n' (by omega) le_rfl le_rfl
  · exact ih₃ (size N') (by omega) N' n' (by omega) (by omega) le_rfl

/-! ### Transitivity -/

/-- Where the last rule acts. -/
theorem Cmp.stage {n : ℕ} {X N : T} (h : Cmp n X N) :
    (∃ N₁, HS N N₁ ∧ Cmp n X N₁) ∨ (∃ q₁ q₂ z w, N = pr q₁ q₂ z w) ∨
    (∃ k, N = .c k ∧ Hs X (.c k)) ∨
    (∃ m₁ m₂ p q P Q F G, N = .a q F G ∧ Hs X (.a p P Q) ∧ Cmp m₁ P F ∧ Cmp m₂ Q G ∧ m₁ + m₂ = n) ∨
    (∃ m₁ m₂ p₁ p₂ x y, Hs X (pr p₁ p₂ x y) ∧ NoP N ∧ Cmp m₁ x (pj false N) ∧
      Cmp m₂ y (pj true N) ∧ m₁ + m₂ + 1 = n) := by
  cases h with
  | «at» r s =>
    rcases s.cases_head with rfl | ⟨_, k, s⟩
    exacts [.inr (.inr (.inl ⟨_, rfl, r⟩)), .inl ⟨_, k, .at r s⟩]
  | ap r s h₁ h₂ =>
    rcases s.cases_head with rfl | ⟨_, k, s⟩
    exacts [.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, r, h₁, h₂, rfl⟩))),
      .inl ⟨_, k, .ap r s h₁ h₂⟩]
  | pp r s h₁ h₂ =>
    rcases s.cases_head with rfl | ⟨_, k, s⟩
    exacts [.inr (.inl ⟨_, _, _, _, rfl⟩), .inl ⟨_, k, .pp r s h₁ h₂⟩]
  | np r s h₁ h₂ =>
    rcases s.cases_head with rfl | ⟨_, k, s⟩
    exacts [.inr (.inl ⟨_, _, _, _, rfl⟩), .inl ⟨_, k, .np r s h₁ h₂⟩]
  | pn r s h₁ h₂ => exact .inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, r, s, h₁, h₂, rfl⟩)))

/-- Removing one projection from both sides. -/
theorem Cm.unproj {X Y : T} {i : Bool} (hX : NoP X) (hY : NoP Y) (h : Cm (pj i X) (pj i Y)) :
    Cm X Y := by
  obtain ⟨n, h⟩ := h
  cases h with
  | «at» r => obtain ⟨_, e, -⟩ := hX.path r.rs; cases e
  | ap r s _ h =>
    obtain ⟨_, e, r⟩ := hX.path r.rs; cases e
    obtain ⟨_, e, s⟩ := hY.path s.rs; cases e
    exact ⟨_, (h.expL r).expR s⟩
  | pp r => exact absurd r (hX.pi _ _ _ _)
  | pn r => exact absurd r (hX.pi _ _ _ _)
  | np _ s => exact absurd s (hY.pi _ _ _ _)

theorem nop_or (X : T) : NoP X ∨ ∃ p₁ p₂ x y, Hs X (pr p₁ p₂ x y) := by
  by_cases h : NoP X
  · exact .inl h
  · simp only [NoP, not_forall, not_not] at h; exact .inr h

/-- **Transitivity**, through a term with finite indices. -/
theorem Cmp.trans_fin (N : T) (c : ℕ) : ∀ {n m : ℕ} {X Y : T}, n + m = c → Fin N → Inf X → Inf Y →
    Cmp n X N → Cmp m Y N → Cm X Y := by
  induction N, c using meas with
  | _ N c ih =>
  -- the rule for a pair on one side only
  have PN : ∀ {n m : ℕ} {X Y : T}, n + m = c → Fin N → Inf X → Inf Y → Cmp m Y N →
      (∃ m₁ m₂ p₁ p₂ x y, Hs X (pr p₁ p₂ x y) ∧ NoP N ∧ Cmp m₁ x (pj false N) ∧
        Cmp m₂ y (pj true N) ∧ m₁ + m₂ + 1 = n) → Cm X Y := by
    rintro n m X Y e f iX iY hY ⟨m₁, m₂, p₁, p₂, x, y, r, -, h₁, h₂, e'⟩
    have i := r.inf iX
    have fp : ∀ i, Fin (pj i N) := fun _ => ⟨.inl trivial, trivial, f⟩
    have c₁ : Cm x (pj false Y) := ih (pj false N) (m₁ + (0 + m))
      (.inr ⟨(wt_pi _ _ _).le, .inl (by omega)⟩) rfl (fp _) i.2.1.2.2 (iY.pj _) h₁
      (.ap .refl .refl (.refl _) hY)
    have c₂ : Cm y (pj true Y) := ih (pj true N) (m₂ + (0 + m))
      (.inr ⟨(wt_pi _ _ _).le, .inl (by omega)⟩) rfl (fp _) i.2.2 (iY.pj _) h₂
      (.ap .refl .refl (.refl _) hY)
    rcases nop_or Y with n | ⟨_, _, _, _, s⟩
    · exact .pn r n c₁ c₂
    · exact .pp r s (c₁.fwdR i.2.1.2.2 (s.sel false)) (c₂.fwdR i.2.2 (s.sel true))
  intro n m X Y e f iX iY hX hY
  have move : ∀ {N₁}, HS N N₁ → Cm X N₁ → Cm Y N₁ → Cm X Y := by
    rintro N₁ s ⟨_, h⟩ ⟨_, h'⟩
    obtain ⟨f', l⟩ := s.1.wt rfl f
    exact ih N₁ _ (.inl l) rfl f' iX iY h h'
  have pair : ∀ {q₁ q₂ z w}, N = pr q₁ q₂ z w → Cm X Y := by
    rintro q₁ q₂ z w rfl
    have ih₁ : ∀ {A B}, Inf A → Inf B → Cm A z → Cm B z → Cm A B := fun a b ⟨_, h⟩ ⟨_, h'⟩ =>
      ih z _ (.inl wt_pair.1) rfl f.2.1.2.2 a b h h'
    have ih₂ : ∀ {A B}, Inf A → Inf B → Cm A w → Cm B w → Cm A B := fun a b ⟨_, h⟩ ⟨_, h'⟩ =>
      ih w _ (.inl wt_pair.2) rfl f.2.2 a b h h'
    rcases Cm.pair_inv ⟨_, hX⟩ with ⟨_, _, _, _, r, a, b⟩ | ⟨r, a, b⟩ <;>
      rcases Cm.pair_inv ⟨_, hY⟩ with ⟨_, _, _, _, s, a', b'⟩ | ⟨s, a', b'⟩
    · have i := r.inf iX; have j := s.inf iY
      exact .pp r s (ih₁ i.2.1.2.2 j.2.1.2.2 a a') (ih₂ i.2.2 j.2.2 b b')
    · have i := r.inf iX
      exact .pn r s (ih₁ i.2.1.2.2 (iY.pj _) a a') (ih₂ i.2.2 (iY.pj _) b b')
    · have j := s.inf iY
      exact .np r s (ih₁ (iX.pj _) j.2.1.2.2 a a') (ih₂ (iX.pj _) j.2.2 b b')
    · exact .unproj r s (ih₁ (iX.pj _) (iY.pj _) a a')
  rcases hX.stage with ⟨_, s, h⟩ | ⟨_, _, _, _, e⟩ | hX' | hX' | hX'
  · exact move s ⟨_, h⟩ (Cm.fwdR iY ⟨_, hY⟩ (.single s))
  · exact pair e
  · rcases hY.stage with ⟨_, s, h⟩ | ⟨_, _, _, _, e⟩ | hY' | hY' | hY'
    · exact move s (Cm.fwdR iX ⟨_, hX⟩ (.single s)) ⟨_, h⟩
    · exact pair e
    · obtain ⟨k, rfl, r⟩ := hX'
      obtain ⟨_, e, s⟩ := hY'
      cases e; exact ⟨_, .at r s⟩
    · obtain ⟨k, rfl, r⟩ := hX'
      obtain ⟨_, _, _, _, _, _, _, _, e, -⟩ := hY'
      cases e
    · exact (PN (by omega) f iY iX hX hY').symm
  · rcases hY.stage with ⟨_, s, h⟩ | ⟨_, _, _, _, e⟩ | hY' | hY' | hY'
    · exact move s (Cm.fwdR iX ⟨_, hX⟩ (.single s)) ⟨_, h⟩
    · exact pair e
    · obtain ⟨_, _, _, _, _, _, _, _, rfl, -⟩ := hX'
      obtain ⟨_, e, -⟩ := hY'
      cases e
    · obtain ⟨m₁, m₂, _, _, P, Q, F, G, rfl, r, h₁, h₂, e₁⟩ := hX'
      obtain ⟨m₃, m₄, _, _, P', Q', _, _, e', s, h₃, h₄, e₂⟩ := hY'
      cases e'
      have i := r.inf iX
      have j := s.inf iY
      have c₁ := ih F (m₁ + m₃) (.inr ⟨wt_left, .inr ⟨by omega, by simp only [size]; omega⟩⟩) rfl
        f.2.1 i.2.1 j.2.1 h₁ h₃
      have c₂ := ih G (m₂ + m₄) (.inr ⟨wt_right, .inr ⟨by omega, by simp only [size]; omega⟩⟩) rfl
        f.2.2 i.2.2 j.2.2 h₂ h₄
      exact ((c₁.app c₂).expL r).expR s
    · exact (PN (by omega) f iY iX hX hY').symm
  · exact PN e f iX iY hY hX'

/-- **The comparison is transitive.** -/
theorem Cm.trans {X Y : T} {t : Tm} (iX : Inf X) (iY : Inf Y) (h : Cm X (mk none t))
    (h' : Cm (mk none t) Y) : Cm X Y := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'.symm
  obtain ⟨k, H⟩ := h.lift (inf_mk t)
  obtain ⟨l, H'⟩ := h'.lift (inf_mk t)
  have g := good_mk (max k l) t
  obtain ⟨_, a⟩ := H _ (sk_mk _ _ t) (g.mono (le_max_left _ _))
  obtain ⟨_, b⟩ := H' _ (sk_mk _ _ t) (g.mono (le_max_right _ _))
  exact Cmp.trans_fin _ _ rfl (fin_mk _ t) iX iY a b

/-- **The conversion is contained in the comparison.** -/
theorem cm_of_conv {t u : Tm} (h : Conv t u) : Cm (mk none t) (mk none u) := by
  induction h using Conv.closure_induction with
  | I t => exact (Cm.refl _).expL (.single ⟨.I _ .inf, np_app nofun⟩)
  | K t u => exact (Cm.refl _).expL (.single ⟨.K _ _ .inf, np_app nofun⟩)
  | S t u v => exact (Cm.refl _).expL (.single ⟨.S _ _ _ .inf, np_app nofun⟩)
  | fst t u => exact (Cm.refl _).expL (Hs.sel (y := mk none t) (z := mk none u) false .refl)
  | snd t u => exact (Cm.refl _).expL (Hs.sel (y := mk none t) (z := mk none u) true .refl)
  | sp t => exact .sp _
  | appL u _ ih => exact ih.app (.refl _)
  | appR t _ ih => exact (Cm.refl _).app ih
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact .trans (inf_mk _) (inf_mk _) ih₁ ih₂

/-! ### A common reduct -/

theorem W.cv {x y : T} (h : Cv x y) : ∀ u, Cv (W u x) (W u y)
  | [] => h
  | (_, _) :: u => Conv.appR _ (W.cv h u)

/-- **Removing projections**: `X` compares with some `V₀`, and `V` reduces to `π_u V₀`. -/
theorem Cmp.strip {X : T} (hX : NoP X) {n : ℕ} {Z V : T} (h : Cmp n Z V) :
    ∀ {p} {i : Bool} {u : List (Option ℕ × Bool)}, Hs (.a p (pi i) (W u X)) Z →
      ∃ V₀ m, m ≤ n ∧ Cmp m X V₀ ∧ (Fin V → Fin V₀ ∧ wt V₀ ≤ wt V) ∧
        Reds V.er (W ((p, i) :: u) V₀).er := by
  have hW : ∀ u, NoP (W u X) := by
    intro u
    induction u with
    | nil => exact hX
    | cons a u ih => exact ih.pi
  induction h with
  | «at» r => intro p i u k; obtain ⟨_, e, -⟩ := (hW u).path (Hs.rs (k.trans r)); cases e
  | pp r => intro p i u k; exact absurd (k.trans r) ((hW u).pi _ _ _ _)
  | pn r => intro p i u k; exact absurd (k.trans r) ((hW u).pi _ _ _ _)
  | @ap m₁ m₂ _ q Z V P Q F G r s h₁ h₂ _ ih₂ =>
    intro p i u k
    obtain ⟨_, e, r⟩ := (hW u).path (Hs.rs (k.trans r))
    cases e
    obtain ⟨f, k, t⟩ := (Cm.symm ⟨_, h₁⟩).fn (.prj i)
    cases k
    have sr : Reds V.er (Tm.app (prj i) G.er) := s.rs.red.trans (reds_appL _ t.red)
    have w : Fin V → Fin G ∧ wt G ≤ wt V := fun f =>
      ⟨(s.wt f).1.2.2, wt_right.trans (s.wt f).2⟩
    cases u with
    | nil => exact ⟨G, m₂, by omega, h₂.expL r, w, sr⟩
    | cons a u =>
      obtain ⟨V₀, m, l, c, w', t'⟩ := ih₂ r
      exact ⟨V₀, m, by omega, c, fun f => ⟨(w' (w f).1).1, (w' (w f).1).2.trans (w f).2⟩,
        sr.trans (reds_appR _ t')⟩
  | np _ s _ _ ih₁ ih₂ =>
    intro p i u k
    obtain ⟨V₀, m, l, c, w, t⟩ := ih₁ (u := (p, i) :: u) (k.pi none false)
    obtain ⟨V₁, _, _, c', -, t'⟩ := ih₂ (u := (p, i) :: u) (k.pi none true)
    refine ⟨V₀, m, by omega, c, fun f => ?_, (s.rs.red.trans (reds_pair t t')).tail
      (.spL (W.cv (c.cv.symm.trans c'.cv) ((p, i) :: u)))⟩
    have := s.wt f
    exact ⟨(w this.1.2.1.2.2).1, ((w this.1.2.1.2.2).2.trans wt_pair.1.le).trans this.2⟩

/-- **A common reduct.** -/
theorem Cmp.join (N : T) (c : ℕ) : ∀ {M : T}, Fin N → Cmp c M N →
    ∃ d, Reds M.er d ∧ Reds N.er d := by
  induction N, c using meas with
  | _ N c ih =>
  intro M f h
  cases h with
  | «at» r s => exact ⟨_, r.rs.red, s.rs.red⟩
  | @ap m₁ m₂ _ _ _ _ P Q F G r s h₁ h₂ =>
    rcases s.cases_head with rfl | ⟨N₁, k, s'⟩
    · obtain ⟨d, a, a'⟩ := ih F m₁ (.inr ⟨wt_left, .inr ⟨by omega, by simp only [size]; omega⟩⟩)
        f.2.1 h₁
      obtain ⟨e, b, b'⟩ := ih G m₂ (.inr ⟨wt_right, .inr ⟨by omega, by simp only [size]; omega⟩⟩)
        f.2.2 h₂
      exact ⟨_, r.rs.red.trans (reds_app a b), reds_app a' b'⟩
    · obtain ⟨f₁, l⟩ := k.1.wt rfl f
      obtain ⟨d, a, a'⟩ := ih N₁ _ (.inl l) f₁ (.ap r s' h₁ h₂)
      exact ⟨d, a, (Rs.red (.single k.1)).trans a'⟩
  | pp r s h₁ h₂ =>
    have w := s.wt f
    obtain ⟨d, a, a'⟩ := ih _ _ (.inl (wt_pair.1.trans_le w.2)) w.1.2.1.2.2 h₁
    obtain ⟨e, b, b'⟩ := ih _ _ (.inl (wt_pair.2.trans_le w.2)) w.1.2.2 h₂
    exact ⟨_, r.rs.red.trans (reds_pair a b), s.rs.red.trans (reds_pair a' b')⟩
  | np r s h₁ h₂ =>
    have w := s.wt f
    obtain ⟨V₀, _, _, c₀, w₀, t₀⟩ := h₁.strip r (u := []) .refl
    obtain ⟨V₁, _, _, c₁, -, t₁⟩ := h₂.strip r (u := []) .refl
    obtain ⟨f₀, l⟩ := w₀ w.1.2.1.2.2
    obtain ⟨d, a, a'⟩ := ih V₀ _ (.inl ((l.trans_lt wt_pair.1).trans_le w.2)) f₀ c₀
    exact ⟨d, a, ((s.rs.red.trans (reds_pair t₀ t₁)).tail (.spL (c₀.cv.symm.trans c₁.cv))).trans a'⟩
  | @pn m₁ m₂ _ _ _ _ x y r s h₁ h₂ =>
    obtain ⟨V₀, _, _, c₀, -, t₀⟩ := h₁.symm.strip s (u := []) .refl
    obtain ⟨V₁, _, _, c₁, -, t₁⟩ := h₂.symm.strip s (u := []) .refl
    obtain ⟨d, a, a'⟩ := ih N _ (.inr ⟨le_rfl, .inl (by omega)⟩) f c₀.symm
    exact ⟨d, ((r.rs.red.trans (reds_pair t₀ t₁)).tail (.spL (c₀.cv.symm.trans c₁.cv))).trans a, a'⟩

end Idx

/-- Convertible terms have a common reduct. -/
theorem common_reduct {t u : Tm} (h : Conv t u) : ∃ d, Reds t d ∧ Reds u d := by
  obtain ⟨_, h⟩ := Idx.cm_of_conv h
  obtain ⟨k, H⟩ := h.lift (Idx.inf_mk u)
  obtain ⟨_, h⟩ := H _ (Idx.sk_mk _ _ u) (Idx.good_mk k u)
  simpa only [Idx.er_mk] using Idx.Cmp.join _ _ (Idx.fin_mk k u) h

end CLPair
