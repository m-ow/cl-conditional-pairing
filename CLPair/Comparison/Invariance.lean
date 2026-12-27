module

public import CLPair.Comparison.StrictStep

/-!
# The comparison does not change along the strict steps

* `Cmp.symm`, `Cm.refl`, `Cm.app`, `Cm.sp`: reflexive, symmetric, a congruence, and it has the
  rules.
* `Cmp.tower`: what compares with `π_v F`, `F` functional, reduces strictly to `π_v F'`.
* `inv`: invariance along the strict steps of the right term.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

open Relation (ReflTransGen)

namespace Idx

open T

/-! ### First properties -/

theorem Cmp.symm {n : ℕ} {M N : T} (h : Cmp n M N) : Cmp n N M := by
  induction h with
  | «at» r s => exact .at s r
  | ap r s _ _ ih₁ ih₂ => exact .ap s r ih₁ ih₂
  | pp r s _ _ ih₁ ih₂ => exact .pp s r ih₁ ih₂
  | pn r s _ _ ih₁ ih₂ => exact .np s r ih₁ ih₂
  | np r s _ _ ih₁ ih₂ => exact .pn s r ih₁ ih₂

theorem Cm.symm {M N : T} (h : Cm M N) : Cm N M := h.imp fun _ h => h.symm

theorem Cmp.refl : ∀ t : T, Cmp 0 t t
  | .c _ => .at .refl .refl
  | .a _ t u => .ap .refl .refl (Cmp.refl t) (Cmp.refl u)

theorem Cm.refl (t : T) : Cm t t := ⟨0, .refl t⟩

theorem Cm.app {p q} {P Q F G : T} (h : Cm P F) (h' : Cm Q G) : Cm (.a p P Q) (.a q F G) :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, .ap .refl .refl h h'⟩

theorem NoP.exp {x y : T} (r : Hs x y) (h : NoP y) : NoP x := fun _ _ _ _ k =>
  h _ _ _ _ (k.to_pair r)

/-- Expansion by the head. -/
theorem Cmp.expR {n : ℕ} {M N N' : T} (h : Cmp n M N') (r : Hs N N') : Cmp n M N := by
  induction h generalizing N with
  | «at» k s => exact .at k (r.trans s)
  | ap k s h₁ h₂ => exact .ap k (r.trans s) h₁ h₂
  | pp k s h₁ h₂ => exact .pp k (r.trans s) h₁ h₂
  | pn k s _ _ ih₁ ih₂ => exact .pn k (s.exp r) (ih₁ (r.pi _ _)) (ih₂ (r.pi _ _))
  | np k s h₁ h₂ => exact .np k (r.trans s) h₁ h₂

theorem Cmp.expL {n : ℕ} {M M' N : T} (h : Cmp n M' N) (r : Hs M M') : Cmp n M N :=
  (h.symm.expR r).symm

theorem Cm.expR {M N N' : T} (h : Cm M N') (r : Hs N N') : Cm M N := h.imp fun _ h => h.expR r
theorem Cm.expL {M M' N : T} (h : Cm M' N) (r : Hs M M') : Cm M N := h.imp fun _ h => h.expL r

theorem Cmp.cv {n : ℕ} {M N : T} (h : Cmp n M N) : Cv M N := by
  unfold Cv
  induction h with
  | «at» r s => exact Conv.trans r.rs.cv s.rs.cv.symm
  | ap r s _ _ ih₁ ih₂ => exact Conv.trans r.rs.cv (Conv.trans (conv_app ih₁ ih₂) s.rs.cv.symm)
  | pp r s _ _ ih₁ ih₂ =>
    exact Conv.trans r.rs.cv (Conv.trans (conv_mkPair ih₁ ih₂) s.rs.cv.symm)
  | pn r s _ _ ih₁ ih₂ =>
    exact Conv.trans r.rs.cv (Conv.trans (conv_mkPair ih₁ ih₂) (Conv.sp _))
  | np r s _ _ ih₁ ih₂ =>
    exact Conv.symm (Conv.trans s.rs.cv
      (Conv.trans (conv_mkPair ih₁ ih₂).symm (Conv.sp _)))

theorem Cm.cv {M N : T} (h : Cm M N) : Cv M N := let ⟨_, h⟩ := h; h.cv

theorem Cm.pp {M N x y z w : T} {p₁ p₂ q₁ q₂} (r : Hs M (pr p₁ p₂ x y)) (s : Hs N (pr q₁ q₂ z w))
    (h : Cm x z) (h' : Cm y w) : Cm M N :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, .pp r s h h'⟩

theorem Cm.pn {M N x y : T} {p₁ p₂} (r : Hs M (pr p₁ p₂ x y)) (s : NoP N)
    (h : Cm x (pj false N)) (h' : Cm y (pj true N)) : Cm M N :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, .pn r s h h'⟩

theorem Cm.np {M N z w : T} {q₁ q₂} (r : NoP M) (s : Hs N (pr q₁ q₂ z w))
    (h : Cm (pj false M) z) (h' : Cm (pj true M) w) : Cm M N :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, .np r s h h'⟩

/-- Surjective pairing. -/
theorem Cm.sp {p q} (x : T) : Cm (pr p q (pj false x) (pj true x)) x := by
  by_cases h : NoP x
  · exact .pn .refl h (.refl _) (.refl _)
  · simp only [NoP, not_forall, not_not] at h
    obtain ⟨_, _, y, z, r⟩ := h
    exact .pp .refl r ((Cm.refl y).expL (r.sel false)) ((Cm.refl z).expL (r.sel true))

/-! ### Infinite indices -/

/-- All the indices are infinite. -/
def Inf : T → Prop
  | .c _ => True
  | .a p x y => p = none ∧ Inf x ∧ Inf y

theorem R.inf {b : Bool} {x y : T} (h : R b x y) : Inf x → Inf y := by
  induction h with
  | I t => exact fun h => h.2.2
  | K => exact fun h => h.2.1.2.2
  | S t u v d =>
    rintro ⟨rfl, ⟨-, ⟨-, -, ht⟩, hu⟩, hv⟩; cases d; exact ⟨rfl, ⟨rfl, ht, hv⟩, rfl, hu, hv⟩
  | proj i => intro h; cases i; exacts [h.2.2.2.1.2.2, h.2.2.2.2]
  | appL _ _ _ ih => exact fun h => ⟨h.1, ih h.2.1, h.2.2⟩
  | arg _ _ _ _ ih => exact fun h => ⟨h.1, h.2.1, ih h.2.2⟩
  | left _ _ _ _ ih => exact fun h => ⟨h.1, ⟨h.2.1.1, trivial, ih h.2.1.2.2⟩, h.2.2⟩
  | col => exact fun h => h.2.1.2.2.2.2
  | refl => exact id
  | head _ _ ih₁ ih₂ => exact ih₂ ∘ ih₁

theorem Rs.inf {x y : T} (r : Rs x y) (h : Inf x) : Inf y := r.r.inf h
theorem Hs.inf {x y : T} (r : Hs x y) (h : Inf x) : Inf y := r.rs.inf h
theorem Inf.pj {x : T} (h : Inf x) (i : Bool) : Inf (pj i x) := ⟨rfl, trivial, h⟩

/-! ### Words of projections -/

/-- A term under projections with indices. -/
def W : List (Option ℕ × Bool) → T → T
  | [], x => x
  | (p, i) :: u, x => .a p (pi i) (W u x)

theorem W_append (u v : List (Option ℕ × Bool)) (x : T) : W (u ++ v) x = W u (W v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, W, ih]

theorem Hs.W {x y : T} (h : Hs x y) : ∀ u, Hs (W u x) (W u y)
  | [] => h
  | (p, i) :: u => (Hs.W h u).pi p i

theorem HS.W {x y : T} (h : HS x y) : ∀ u, HS (Idx.W u x) (Idx.W u y)
  | [] => h
  | (p, i) :: u => (HS.W h u).pi p i

/-! ### Towers -/

/-- Functional terms, compared rule by rule. -/
inductive FF : T → T → Prop where
  | c {k : Con} : FF (.c k) (.c k)
  | a {p q} {P F Q G : T} : FF P F → Cm Q G → FF (.a p P Q) (.a q F G)

theorem FF.cm {f F : T} (h : FF f F) : Cm f F := by
  induction h with
  | c => exact .refl _
  | a _ h ih => exact ih.app h

theorem FF.fn {f F : T} (h : FF f F) (hF : Fn F) : Fn f := by
  cases hF with
  | K₁ | S₁ | D₁ => cases h with | a h _ => cases h; constructor
  | S₂ => cases h with | a h _ => cases h with | a h _ => cases h; constructor
  | _ => cases h; constructor

theorem Fn.left {q} {F G : T} (h : Fn (.a q F G)) : Fn F := by cases h <;> constructor

theorem Tw.fn {v : List Bool} {F K : T} (h : Tw v F K) : Fn F := by
  induction h with
  | nil h => exact h
  | cons _ _ _ ih => exact ih

theorem Tw.cm {v : List Bool} {f F Z K : T} (h : Tw v f Z) (h' : Tw v F K) (k : FF f F) :
    Cm Z K := by
  induction h generalizing K with
  | nil => cases h'; exact k.cm
  | cons p i _ ih => cases h' with | cons _ _ h' => exact (Cm.refl _).app (ih h' k)

/-- **Towers.** -/
theorem Cmp.tower {n : ℕ} {X N : T} (h : Cmp n X N) : ∀ {v : List Bool} {F : T}, Tw v F N →
    ∀ u : List (Option ℕ × Bool), ∃ f Z, FF f F ∧ Tw (u.map Prod.snd ++ v) f Z ∧ Rs (W u X) Z := by
  have wrap : ∀ {v : List Bool} {F Z : T}, Tw v F Z → ∀ u : List (Option ℕ × Bool),
      Tw (u.map Prod.snd ++ v) F (W u Z) := by
    intro v F Z h u
    induction u with
    | nil => exact h
    | cons a u ih => exact .cons _ _ ih
  induction h with
  | «at» r s =>
    intro v F k u
    cases (Rs.stuck s.rs fun _ => k.stuck)
    cases k
    exact ⟨_, _, .c, wrap (.nil ‹_›) u, (Hs.W r u).rs⟩
  | @ap _ _ p q' X N P Q F G r s h₁ h₂ ih₁ ih₂ =>
    intro v F₀ k u
    cases (Rs.stuck s.rs fun _ => k.stuck)
    cases k with
    | nil hF =>
      obtain ⟨f, Z, k, k', s⟩ := ih₁ (.nil hF.left) []
      cases k'
      have k := FF.a (p := p) (q := q') k ⟨_, h₂⟩
      exact ⟨_, _, k, wrap (.nil (k.fn hF)) u, (Hs.W (r.trans (s.app p Q)) u).rs⟩
    | cons _ i k₀ =>
      obtain ⟨f, Z, k, k', s⟩ := ih₁ (.nil (.prj i)) []
      cases k'; cases k
      obtain ⟨f, Z, k, k', s'⟩ := ih₂ k₀ (u ++ [(p, i)])
      rw [W_append] at s'
      exact ⟨f, Z, k, by simpa using k', (Hs.W (r.trans (s.app p Q)) u).rs.trans s'⟩
  | pp _ s =>
    intro v F k; exact absurd (Rs.stuck s.rs fun _ => k.stuck) fun e => k.np _ _ _ _ e.symm
  | np _ s =>
    intro v F k; exact absurd (Rs.stuck s.rs fun _ => k.stuck) fun e => k.np _ _ _ _ e.symm
  | @pn m n _ _ X N x y r s h₁ h₂ ih₁ ih₂ =>
    intro v F k u
    rcases List.eq_nil_or_concat u with rfl | ⟨u, ⟨p, i⟩, rfl⟩
    · obtain ⟨f, Z, k₁, k₁', s₁⟩ := ih₁ (.cons _ _ k) []
      obtain ⟨g, Z', k₂, k₂', s₂⟩ := ih₂ (.cons _ _ k) []
      cases k₁' with | cons _ _ k₁' => cases k₂' with | cons _ _ k₂' =>
      have c := (Cmp.pn r s h₁ h₂).cv
      exact ⟨f, _, k₁, k₁', Rs.of_proj (p := none) (q := none) k₁' k₂'
        ((r.sel false).rs.trans s₁) ((r.sel true).rs.trans s₂)
        (c.trans (k₁'.cm k k₁).cv.symm) (c.trans (k₂'.cm k k₂).cv.symm)⟩
    · simp only [List.concat_eq_append, W_append, List.map_append, List.append_assoc]
      cases i with
      | false =>
        obtain ⟨f, Z, k₁, k₁', s₁⟩ := ih₁ (.cons _ _ k) u
        exact ⟨f, Z, k₁, k₁', (Hs.W (r.sel false) u).rs.trans s₁⟩
      | true =>
        obtain ⟨f, Z, k₁, k₁', s₁⟩ := ih₂ (.cons _ _ k) u
        exact ⟨f, Z, k₁, k₁', (Hs.W (r.sel true) u).rs.trans s₁⟩

/-- What compares with a functional term. -/
theorem Cm.fn {X F : T} (h : Cm X F) (hF : Fn F) : ∃ f, FF f F ∧ Rs X f := by
  obtain ⟨n, h⟩ := h
  obtain ⟨f, Z, k, k', s⟩ := h.tower (.nil hF) []
  cases k'
  exact ⟨_, k, s⟩

/-- What compares with a pair. -/
theorem Cm.pair_inv {X x y : T} {q₁ q₂} (h : Cm X (pr q₁ q₂ x y)) :
    (∃ p₁ p₂ x' y', Hs X (pr p₁ p₂ x' y') ∧ Cm x' x ∧ Cm y' y) ∨
      (NoP X ∧ Cm (pj false X) x ∧ Cm (pj true X) y) := by
  obtain ⟨n, h⟩ := h
  generalize e : pr q₁ q₂ x y = N at h
  cases h with
  | «at» r s => subst e; cases s.pair
  | ap r s h₁ h₂ =>
    subst e; cases s.pair
    obtain ⟨f, k, s⟩ := Cm.fn ⟨_, h₁⟩ (.D₁ _ _)
    cases k with | a k k' => cases k; exact .inl ⟨_, _, _, _, r.trans (s.app _ _), k', _, h₂⟩
  | pp r s h₁ h₂ => subst e; cases s.pair; exact .inl ⟨_, _, _, _, r, ⟨_, h₁⟩, _, h₂⟩
  | pn _ s => subst e; exact absurd .refl (s _ _ _ _)
  | np r s h₁ h₂ => subst e; cases s.pair; exact .inr ⟨r, ⟨_, h₁⟩, _, h₂⟩

/-! ### Invariance -/

/-- From the step of the term itself to the step under a word. -/
theorem inv_of_root {N N₁ : T} (s : HS N N₁)
    (H : ∀ {X P Q F G : T} {p q}, Inf X → N = .a q F G → Cm P F → Cm Q G → Hs X (.a p P Q) →
      Cm X N₁) :
    ∀ {n : ℕ} {X M : T}, Cmp n X M → Inf X → ∀ u, M = W u N → Cm X (W u N₁) := by
  intro n X M h
  induction h with
  | «at» r k =>
    rintro hX u rfl
    rcases k.cases_head with e | ⟨_, k, k'⟩
    · have := s.W u; rw [e] at this; exact absurd this.1 not_c
    · cases (s.W u).det k; exact ⟨_, .at r k'⟩
  | ap r k h₁ h₂ _ ih₂ =>
    rintro hX u rfl
    rcases k.cases_head with e | ⟨_, k, k'⟩
    · cases u with
      | nil => exact H hX e ⟨_, h₁⟩ ⟨_, h₂⟩ r
      | cons a u =>
        cases e
        exact (Cm.app ⟨_, h₁⟩ (ih₂ (r.inf hX).2.2 u rfl)).expL r
    · cases (s.W u).det k; exact ⟨_, .ap r k' h₁ h₂⟩
  | pp r k h₁ h₂ =>
    rintro hX u rfl
    rcases k.cases_head with e | ⟨_, k, k'⟩
    · exact absurd e ((s.W u).2 _ _ _ _)
    · cases (s.W u).det k; exact ⟨_, .pp r k' h₁ h₂⟩
  | np r k h₁ h₂ =>
    rintro hX u rfl
    rcases k.cases_head with e | ⟨_, k, k'⟩
    · exact absurd e ((s.W u).2 _ _ _ _)
    · cases (s.W u).det k; exact ⟨_, .np r k' h₁ h₂⟩
  | pn r k _ _ ih₁ ih₂ =>
    rintro hX u rfl
    have i := r.inf hX
    exact .pn r (k.fwd (.single (s.W u))) (ih₁ i.2.1.2.2 ((none, false) :: u) rfl)
      (ih₂ i.2.2 ((none, true) :: u) rfl)

/-- **Invariance.** -/
theorem inv {b : Bool} {N N₁ : T} (h : R b N N₁) :
    (∀ {X}, Inf X → Cm X N → ∃ X₁, Rs X X₁ ∧ Cm X₁ N₁) ∧
      (b = false → NP N → ∀ u {X}, Inf X → Cm X (W u N) → Cm X (W u N₁)) := by
  have mk : ∀ {N N₁ : T}, R false N N₁ → NP N →
      (∀ u {X}, Inf X → Cm X (W u N) → Cm X (W u N₁)) →
      (∀ {X}, Inf X → Cm X N → ∃ X₁, Rs X X₁ ∧ Cm X₁ N₁) ∧
      (false = false → NP N → ∀ u {X}, Inf X → Cm X (W u N) → Cm X (W u N₁)) :=
    fun _ _ H => ⟨fun i c => ⟨_, .refl, H [] i c⟩, fun _ _ => H⟩
  have root : ∀ {N N₁ : T}, R false N N₁ → NP N →
      (∀ {X P Q F G : T} {p q}, Inf X → N = .a q F G → Cm P F → Cm Q G → Hs X (.a p P Q) →
        Cm X N₁) → _ := fun {N N₁} s n H =>
    mk s n fun u {X} i h => h.elim fun _ h => inv_of_root ⟨s, n⟩ H h i u rfl
  induction h with
  | I t d =>
    refine root (.I t d) (np_app nofun) ?_
    intro X P Q F G p q i e h₁ h₂ r
    cases e
    obtain ⟨f, k, s⟩ := h₁.fn .I
    cases k
    cases (r.inf i).1
    exact h₂.expL ((r.trans (s.app _ _)).tail ⟨.I _ .inf, np_app nofun⟩)
  | K t u d =>
    refine root (.K t u d) (np_app nofun) ?_
    intro X P Q F G p q i e h₁ h₂ r
    cases e
    obtain ⟨f, k, s⟩ := h₁.fn (.K₁ _ _)
    cases k with | a k k' =>
    cases k
    cases (r.inf i).1
    exact k'.expL ((r.trans (s.app _ _)).tail ⟨.K _ _ .inf, np_app nofun⟩)
  | S t u v d =>
    refine root (.S t u v d) (np_app nofun) ?_
    intro X P Q F G p q i e h₁ h₂ r
    cases e
    obtain ⟨f, k, s⟩ := h₁.fn (.S₂ _ _ _ _)
    cases k with | a k k' => cases k with | a k k'' =>
    cases k
    cases (r.inf i).1
    exact ((k''.app h₂).app (k'.app h₂)).expL
      ((r.trans (s.app _ _)).tail ⟨.S _ _ _ .inf, np_app nofun⟩)
  | proj j x y =>
    refine root (.proj j x y) np_pi ?_
    intro X P Q F G p q i e h₁ h₂ r
    cases e
    obtain ⟨f, k, s⟩ := h₁.fn (.prj j)
    cases k
    cases (r.inf i).1
    have r := r.trans (s.app _ _)
    rcases h₂.pair_inv with ⟨_, _, _, _, r', c, c'⟩ | ⟨_, c, c'⟩
    · have := r.trans (r'.sel j)
      cases j
      exacts [c.expL this, c'.expL this]
    · cases j
      exacts [c.expL r, c'.expL r]
  | @appL F F' p G s ih =>
    have n : NP (.a p F G) := np_app (by rintro q x rfl; exact not_Dapp s)
    refine root (.appL p G s) n ?_
    intro X P Q F₀ G₀ p' q i e h₁ h₂ r
    cases e
    obtain ⟨P₁, s', c⟩ := ih.1 (r.inf i).2.1 h₁
    exact (c.app h₂).expL (r.trans (s'.app _ _))
  | @arg G G' p j n s ih =>
    refine mk (.arg p j n s) np_pi fun u X i c => ?_
    have := ih.2 rfl n (u ++ [(p, j)]) i (by rw [W_append]; exact c)
    rw [W_append] at this
    exact this
  | @left x x₁ q₁ q₂ y s ih =>
    refine ⟨fun {X} i c => ?_, fun _ n => absurd rfl (n _ _ _ _)⟩
    rcases c.pair_inv with ⟨p₁, p₂, x', y', r, c, c'⟩ | ⟨n, c, c'⟩
    · obtain ⟨x₂, s', k⟩ := ih.1 (r.inf i).2.1.2.2 c
      exact ⟨pr p₁ p₂ x₂ y', r.rs.trans (s'.left _ _ _), .pp .refl .refl k c'⟩
    · obtain ⟨z, s', k⟩ := ih.1 (i.pj false) c
      obtain ⟨X', rfl, t⟩ := n.path s'
      exact ⟨X, .refl, .np n .refl (k.expL (t.pi _ _)) c'⟩
  | @col v F F' K K' d q₁ q₂ q₃ r k k' s e ih =>
    refine ⟨fun {X} i c => ?_, fun _ n => absurd rfl (n _ _ _ _)⟩
    have cX : Cv X K := c.cv.trans (Rs.cv (.single (.col k k' s e)))
    have : ∃ x y, Rs (pj false X) x ∧ Rs (pj true X) y ∧ Cm x (.a q₃ (pi false) K) ∧ Cm y d := by
      rcases c.pair_inv with ⟨_, _, _, _, r, c, c'⟩ | ⟨_, c, c'⟩
      exacts [⟨_, _, (r.sel false).rs, (r.sel true).rs, c, c'⟩, ⟨_, _, .refl, .refl, c, c'⟩]
    obtain ⟨x, y, sx, sy, ⟨_, c₁⟩, c₂⟩ := this
    obtain ⟨f, Z, l, m, t⟩ := c₁.tower (.cons _ _ k) []
    obtain ⟨y₁, t', _, c₂⟩ := ih.1 (sy.inf (i.pj true)) c₂
    obtain ⟨f', Z', l', m', t''⟩ := c₂.tower (.cons _ _ k') []
    cases m with | cons _ _ m => cases m' with | cons _ _ m' =>
    have cm := m.cm k l
    exact ⟨_, Rs.of_proj m m' (sx.trans t) (sy.trans (t'.trans t'')) (cX.trans cm.cv.symm)
      ((cX.trans e).trans (m'.cm k' l').cv.symm), cm⟩
  | refl t => exact ⟨fun _ c => ⟨_, .refl, c⟩, nofun⟩
  | head s _ ih₁ ih₂ =>
    refine ⟨fun i c => ?_, nofun⟩
    obtain ⟨X₁, r, c⟩ := ih₁.1 i c
    obtain ⟨X₂, r', c⟩ := ih₂.1 (r.inf i) c
    exact ⟨X₂, r.trans r', c⟩

/-- **Invariance along the head steps.** -/
theorem Cm.fwdR {X N N₁ : T} (i : Inf X) (h : Cm X N) (r : Hs N N₁) : Cm X N₁ := by
  induction r with
  | refl => exact h
  | tail _ s ih => exact (inv s.1).2 rfl s.2 [] i ih

end Idx

end CLPair
