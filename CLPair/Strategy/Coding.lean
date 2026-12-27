module

public import CLPair.Strategy.Normal
public import Mathlib.Computability.Primrec.List

/-!
# Terms as numbers

`Tm` is `Primcodable` through the bijection `code`. `primrec_tmRec`: recursion on terms is primitive
recursive. `primrec_nfb`: so is the test for normal forms.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair


open Tm

/-! ### The code is a bijection -/

/-- The inverse of `code`. -/
def uncode : ℕ → Tm
  | 0 => .I
  | 1 => .K
  | 2 => .S
  | 3 => .D
  | 4 => .D1
  | 5 => .D2
  | n + 6 =>
    if n % 2 = 0 then .fvar (n / 2)
    else .app (uncode (n / 2).unpair.1) (uncode (n / 2).unpair.2)
decreasing_by
  · have := Nat.unpair_left_le (n / 2); omega
  · have := Nat.unpair_right_le (n / 2); omega

theorem uncode_code (t : Tm) : uncode (code t) = t := by
  induction t with
  | fvar i =>
    rw [code, uncode, ite_eq_left (by omega)]
    congr; omega
  | app t u iht ihu =>
    rw [code, show 2 * Nat.pair (code t) (code u) + 7 = (2 * Nat.pair (code t) (code u) + 1) + 6
      by omega, uncode, ite_eq_right (by omega),
      show (2 * Nat.pair (code t) (code u) + 1) / 2 = Nat.pair (code t) (code u) by omega,
      Nat.unpair_pair, iht, ihu]
  | _ => rw [code, uncode]

theorem code_uncode (n : ℕ) : code (uncode n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => rw [uncode, code]
    | n + 6 =>
      have h₁ := Nat.unpair_left_le (n / 2)
      have h₂ := Nat.unpair_right_le (n / 2)
      rw [uncode]
      split
      · rw [code]; omega
      · rw [code, ih _ (by omega), ih _ (by omega), Nat.pair_unpair]; omega

/-- `code` as an equivalence. -/
def codeEquiv : Tm ≃ ℕ := ⟨code, uncode, uncode_code, code_uncode⟩

instance : Primcodable Tm := Primcodable.ofEquiv ℕ codeEquiv

instance : Inhabited Tm := ⟨.I⟩

/-! ### Automation -/

attribute [local fun_prop] Primrec
attribute [local fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.fst Primrec.snd
  Primrec.pair Primrec.succ Primrec.unpair Primrec.list_length

section Auto

variable {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem primrec_code {f : α → Tm} (hf : Primrec f) : Primrec fun a => code (f a) :=
  (Primrec.of_equiv (e := codeEquiv)).comp hf

@[fun_prop] theorem primrec_uncode {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => uncode (f a) :=
  (Primrec.of_equiv_symm (e := codeEquiv)).comp hf

@[fun_prop] theorem primrec_add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := Primrec.nat_add.comp hf hg

@[fun_prop] theorem primrec_sub {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a - g a := Primrec.nat_sub.comp hf hg

@[fun_prop] theorem primrec_mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := Primrec.nat_mul.comp hf hg

@[fun_prop] theorem primrec_div {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a / g a := Primrec.nat_div.comp hf hg

@[fun_prop] theorem primrec_mod {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a % g a := Primrec.nat_mod.comp hf hg

@[fun_prop] theorem primrec_natPair {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => Nat.pair (f a) (g a) := Primrec₂.natPair.comp hf hg

@[fun_prop] theorem primrec_cons {f : α → β} {g : α → List β} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a :: g a := Primrec.list_cons.comp hf hg

@[fun_prop] theorem primrec_and {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a && g a := Primrec.and.comp hf hg

@[fun_prop] theorem primrec_not {f : α → Bool} (hf : Primrec f) :
    Primrec fun a => !f a := Primrec.not.comp hf

@[fun_prop] theorem primrec_ite {p : α → Prop} [DecidablePred p] {f g : α → σ}
    (hp : Primrec fun a => decide (p a)) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if p a then f a else g a :=
  Primrec.ite (Primrec.primrecPred hp) hf hg

@[fun_prop] theorem primrec_eq [DecidableEq β] {f g : α → β} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => decide (f a = g a) :=
  Primrec.eq.decide.comp hf hg

@[fun_prop] theorem primrec_lt {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => decide (f a < g a) :=
  Primrec.nat_lt.decide.comp hf hg

@[fun_prop] theorem primrec_app {f g : α → Tm} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => Tm.app (f a) (g a) :=
  (by fun_prop : Primrec fun a => uncode (2 * Nat.pair (code (f a)) (code (g a)) + 7)).of_eq
    fun a => uncode_code (.app _ _)

/-! ### Case analysis and recursion on terms -/

@[fun_prop] theorem primrec_elim {t : α → Tm} {p : α → σ} {c : α → Tm → Tm → σ}
    (ht : Primrec t) (hp : Primrec p) (hc : Primrec fun x : α × Tm × Tm => c x.1 x.2.1 x.2.2) :
    Primrec fun a => (t a).elim (p a) (c a) := by
  let n : α → ℕ := fun a => (code (t a) - 7) / 2
  have hn : Primrec n := by fun_prop
  have hc' : Primrec fun a => c a (uncode (n a).unpair.1) (uncode (n a).unpair.2) :=
    hc.comp (by fun_prop : Primrec fun a =>
      (a, uncode (n a).unpair.1, uncode (n a).unpair.2))
  refine (by fun_prop : Primrec fun a =>
    if code (t a) < 6 then p a else if code (t a) % 2 = 0 then p a
    else c a (uncode (n a).unpair.1) (uncode (n a).unpair.2)).of_eq fun a => ?_
  simp only [n]
  cases h : t a with
  | fvar i =>
    rw [code, ite_eq_right (by omega), ite_eq_left (by omega)]
    rfl
  | app s u =>
    rw [code, ite_eq_right (by omega), ite_eq_right (by omega),
      show (2 * Nat.pair (code s) (code u) + 7 - 7) / 2 = Nat.pair (code s) (code u) by omega,
      Nat.unpair_pair, uncode_code, uncode_code]
    rfl
  | _ => rfl

theorem code_lt_appL (t u : Tm) : code t < code (.app t u) := by
  have := Nat.left_le_pair (code t) (code u); simp only [code]; omega

theorem code_lt_appR (t u : Tm) : code u < code (.app t u) := by
  have := Nat.right_le_pair (code t) (code u); simp only [code]; omega

/-- Structural recursion on terms. -/
theorem primrec_tmRec {F : α → Tm → σ} {p : α → Tm → σ} {c : α → Tm → Tm → σ → σ → σ}
    (hp : Primrec fun x : α × Tm => p x.1 x.2)
    (hc : Primrec fun x : α × Tm × Tm × σ × σ => c x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (e : ∀ a t, F a t = t.elim (p a t) fun s u => c a s u (F a s) (F a u)) :
    Primrec₂ F := by
  refine Primrec.nat_omega_rec F (m := fun _ t => code t)
    (l := fun _ t => t.elim [] (fun t u => [t, u]))
    (g := fun a z => z.1.elim (some (p a z.1))
      (fun t u => (z.2[0]?).bind fun s => (z.2[1]?).map (c a t u s)))
    ?_ ?_ ?_ ?_ ?_
  · exact (by fun_prop : Primrec fun x : α × Tm => code x.2)
  · exact (by fun_prop : Primrec fun x : α × Tm => x.2.elim (σ := List Tm)
      [] (fun t u => [t, u]))
  · refine primrec_elim (t := fun x : α × Tm × List σ => x.2.1) (by fun_prop) ?_ ?_
    · exact Primrec.option_some.comp (hp.comp (by fun_prop :
        Primrec fun x : α × Tm × List σ => (x.1, x.2.1)))
    · refine Primrec.option_bind (Primrec.list_getElem?.comp
        (by fun_prop : Primrec fun x : (α × Tm × List σ) × Tm × Tm => x.1.2.2)
        (Primrec.const 0)) ?_
      exact Primrec.option_map (Primrec.list_getElem?.comp
        (by fun_prop : Primrec fun x : ((α × Tm × List σ) × Tm × Tm) × σ => x.1.1.2.2)
        (Primrec.const 1))
        (hc.comp (by fun_prop :
          Primrec fun x : (((α × Tm × List σ) × Tm × Tm) × σ) × σ =>
          (x.1.1.1.1, x.1.1.2.1, x.1.1.2.2, x.1.2, x.2)))
  · rintro a t z hz
    cases t <;> simp only [Tm.elim, List.not_mem_nil, List.mem_cons, or_false] at hz
    rcases hz with rfl | rfl
    exacts [code_lt_appL _ _, code_lt_appR _ _]
  · rintro a t
    rw [e a t]
    cases t <;> simp [Tm.elim]

@[fun_prop] theorem primrec_fn {f : α → Tm} (hf : Primrec f) : Primrec fun a => (f a).fn := by
  unfold Tm.fn; fun_prop

@[fun_prop] theorem primrec_arg {f : α → Tm} (hf : Primrec f) : Primrec fun a => (f a).arg := by
  unfold Tm.arg; fun_prop

end Auto

section Pred

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem primrecPred_eq {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a = g a := Primrec.eq.comp hf hg

theorem primrecPred_exists {f : α → List β} {p : α → β → Prop} (hf : Primrec f)
    (hp : PrimrecPred fun x : α × β => p x.1 x.2) : PrimrecPred fun a => ∃ b ∈ f a, p a b := by
  have : PrimrecRel fun (b : β) (a : α) => p a b := hp.comp (Primrec.snd.pair Primrec.fst)
  exact this.exists_mem_list.comp hf Primrec.id

theorem primrecPred_mem {f : α → List β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => g a ∈ f a :=
  (primrecPred_exists (p := fun a b => b = g a) hf
    (primrecPred_eq Primrec.snd (hg.comp Primrec.fst))).of_eq fun a => by simp

end Pred

/-- Proves `PrimrecPred` goals built from connectives, bounded quantifiers, equalities and
membership. -/
macro "primrec_pred" : tactic => `(tactic|
  ((repeat' first
    | with_reducible apply primrecPred_exists
    | with_reducible apply primrecPred_forall
    | with_reducible apply PrimrecPred.and
    | with_reducible apply PrimrecPred.or
    | with_reducible apply PrimrecPred.not
    | with_reducible apply primrecPred_mem
    | with_reducible apply primrecPred_lt
    | with_reducible apply primrecPred_eq) <;> fun_prop))

theorem primrec_isRedex : Primrec fun x : Tm × Tm => decide (Tm.IsRedex x.1 x.2) := by
  refine PrimrecPred.decide ?_
  unfold Tm.IsRedex
  primrec_pred

@[fun_prop] theorem primrec_nfb {α : Type*} [Primcodable α] {t : α → Tm} (ht : Primrec t) :
    Primrec fun a => Tm.nfb (t a) := by
  have h : Primrec fun x : Unit × Tm × Tm × Bool × Bool =>
      decide (Tm.IsRedex x.2.1 x.2.2.1) :=
    primrec_isRedex.comp (by fun_prop :
      Primrec fun x : Unit × Tm × Tm × Bool × Bool => (x.2.1, x.2.2.1))
  have : Primrec₂ fun (_ : Unit) (t : Tm) => Tm.nfb t :=
    primrec_tmRec (p := fun _ _ => true) (c := fun _ t u a b => a && b && !decide (Tm.IsRedex t u))
      (by fun_prop) (by fun_prop) (fun _ t => by cases t <;> rfl)
  exact this.comp (Primrec.const ()) ht

end CLPair
