module

public import CLPair.Strategy.FixedPoint
public import CLPair.Strategy.Derivation
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The certificate, and the strategy as a table

`tab n` lists the values of `hd` and `one` on the terms with codes below `n`. `CertP l Y V` says
that `Y = V`, or that some `w ≤ code Y` encodes a term `Z` and a derivation of `Z = V`, and the
strategy leads from `Z` to `Y` through terms with codes below `code Y`; it reads the strategy in
`l`, and only on codes below `code Y`. So `tab` is defined by recursion, `cert` from `tab`, and
`tab` lists the values of `hd cert` and `one cert` (`entry_tab`). All of it is primitive
recursive.

`exists_cert`: this certificate is correct, certifies along every orbit that does not repeat a term,
is reflexive, and makes the strategy primitive recursive.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

namespace Cert

open Tm

/-- The values of `hd` and `one`. -/
abbrev Tab : Type := List (Option Tm × Tm)

/-- The value of `hd` in the table. -/
def lookH (l : Tab) (x : Tm) : Option Tm := ((l[code x]?).getD (none, x)).1

/-- The value of `one` in the table. -/
def lookO (l : Tab) (x : Tm) : Tm := ((l[code x]?).getD (none, x)).2

/-- The value of `one` on codes below `c`; the other terms stay put. -/
def lookB (l : Tab) (c : ℕ) (x : Tm) : Tm := if code x < c then lookO l x else x

/-- A term and a derivation. -/
abbrev Wt : Type := Tm × List (Tm × Tm)

/-- The term and the derivation encoded by a number. -/
def wt (w : ℕ) : Wt := (Encodable.decode w : Option Wt).getD (.I, [])

@[simp] theorem wt_encode (v : Wt) : wt (Encodable.encode v) = v := by simp [wt]

/-- `Y = V` is certified, for the strategy tabulated by `l`. -/
def CertP (l : Tab) (Y V : Tm) : Prop :=
  Y = V ∨ ∃ w ∈ List.range (code Y + 1),
    (Valid ConvRule (wt w).2 ∧ ((wt w).1, V) ∈ (wt w).2) ∧
      ∃ j ∈ List.range (code Y + 1), (lookB l (code Y))^[j] (wt w).1 = Y

open Classical in
/-- `CertP` as a Boolean. -/
noncomputable def certB (l : Tab) (Y V : Tm) : Bool := decide (CertP l Y V)

/-- The next entry of the table. -/
noncomputable def entry (l : Tab) : Option Tm × Tm :=
  let r := hdB (certB l) (lookH l) (lookO l) (uncode l.length)
  (r, oneB r (lookO l) (uncode l.length))

/-- The table of the strategy on the codes below `n`. -/
noncomputable def tab : ℕ → Tab
  | 0 => []
  | n + 1 => tab n ++ [entry (tab n)]

/-- **The certificate.** -/
noncomputable def cert (Y V : Tm) : Bool := certB (tab (code Y)) Y V

/-! ### The table is correct -/

@[simp] theorem length_tab (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

theorem tab_getElem? {n i : ℕ} (h : i < n) : (tab n)[i]? = some (entry (tab i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tab]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [List.getElem?_append_left (by simpa using h), ih h]
    · rw [List.getElem?_append_right (by simp)]
      simp

theorem lookH_tab {n : ℕ} {x : Tm} (h : code x < n) :
    lookH (tab n) x = (entry (tab (code x))).1 := by
  rw [lookH, tab_getElem? h]; rfl

theorem lookO_tab {n : ℕ} {x : Tm} (h : code x < n) :
    lookO (tab n) x = (entry (tab (code x))).2 := by
  rw [lookO, tab_getElem? h]; rfl

theorem certB_tab {n : ℕ} {Y : Tm} (V : Tm) (h : code Y ≤ n) :
    certB (tab n) Y V = cert Y V := by
  have e : lookB (tab n) (code Y) = lookB (tab (code Y)) (code Y) := by
    funext x
    unfold lookB
    split
    · rename_i hx
      rw [lookO_tab hx, lookO_tab (hx.trans_le h)]
    · rfl
  unfold cert certB CertP
  rw [e]

/-- The table lists the values of `hd cert` and `one cert`. -/
theorem entry_tab (t : Tm) :
    entry (tab (code t)) = (hd cert t, one cert t) := by
  have hh : ∀ t, (entry (tab (code t))).1 =
      hdB cert (fun x => (entry (tab (code x))).1)
        (fun x => (entry (tab (code x))).2) t := by
    intro t
    refine Eq.trans (b := hdB (certB (tab (code t))) (lookH (tab (code t)))
      (lookO (tab (code t))) t) (by simp only [entry, length_tab, uncode_code]) ?_
    exact hdB_congr (fun Y V h => certB_tab V h.le) (fun x h => lookH_tab h)
      fun x h => lookO_tab h
  have ho : ∀ t, (entry (tab (code t))).2 =
      oneB (entry (tab (code t))).1 (fun x => (entry (tab (code x))).2) t := by
    intro t
    refine Eq.trans (b := oneB (entry (tab (code t))).1 (lookO (tab (code t))) t)
      (by simp only [entry, length_tab, uncode_code]) ?_
    exact oneB_congr fun x h => lookO_tab h
  exact Prod.ext (eq_hd_one hh ho t).1 (eq_hd_one hh ho t).2

theorem lookB_tab {c : ℕ} {x : Tm} (h : code x < c) :
    lookB (tab c) c x = one cert x := by
  rw [lookB, ite_eq_left h, lookO_tab h, entry_tab]

/-- The meaning of the certificate. -/
theorem cert_iff {Y V : Tm} : cert Y V = true ↔ CertP (tab (code Y)) Y V := by
  simp [cert, certB]

/-! ### The table is primitive recursive -/

attribute [local fun_prop] Primrec
attribute [local fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.fst Primrec.snd
  Primrec.pair Primrec.succ Primrec.unpair Primrec.list_length

section Auto

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

@[local fun_prop] theorem primrec_some {f : α → σ} (hf : Primrec f) :
    Primrec fun a => some (f a) := Primrec.option_some.comp hf

@[local fun_prop] theorem primrec_isSome {f : α → Option σ} (hf : Primrec f) :
    Primrec fun a => (f a).isSome := Primrec.option_isSome.comp hf

@[local fun_prop] theorem primrec_getD {f : α → Option σ} {g : α → σ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => (f a).getD (g a) := Primrec.option_getD.comp hf hg

@[local fun_prop] theorem primrec_getElem? {f : α → List σ} {g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => (f a)[g a]? := Primrec.list_getElem?.comp hf hg

@[local fun_prop] theorem primrec_decide_and {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Primrec fun a => decide (p a)) (hq : Primrec fun a => decide (q a)) :
    Primrec fun a => decide (p a ∧ q a) :=
  (Primrec.and.comp hp hq).of_eq fun a => by simp

@[local fun_prop] theorem primrec_decide_or {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Primrec fun a => decide (p a)) (hq : Primrec fun a => decide (q a)) :
    Primrec fun a => decide (p a ∨ q a) :=
  (Primrec.or.comp hp hq).of_eq fun a => by simp

@[local fun_prop] theorem primrec_decide_not {p : α → Prop} [DecidablePred p]
    (hp : Primrec fun a => decide (p a)) : Primrec fun a => decide (¬ p a) :=
  (Primrec.not.comp hp).of_eq fun a => by simp

@[local fun_prop] theorem primrec_lookH {l : α → Tab} {t : α → Tm} (hl : Primrec l)
    (ht : Primrec t) : Primrec fun a => lookH (l a) (t a) := by unfold lookH; fun_prop

@[local fun_prop] theorem primrec_lookO {l : α → Tab} {t : α → Tm} (hl : Primrec l)
    (ht : Primrec t) : Primrec fun a => lookO (l a) (t a) := by unfold lookO; fun_prop

@[local fun_prop] theorem primrec_lookB {l : α → Tab} {c : α → ℕ} {t : α → Tm} (hl : Primrec l)
    (hc : Primrec c) (ht : Primrec t) : Primrec fun a => lookB (l a) (c a) (t a) := by
  unfold lookB; fun_prop

@[local fun_prop] theorem primrec_wt {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => wt (f a) :=
  Primrec.option_getD.comp (Primrec.decode.comp hf) (Primrec.const _)

/-- `tower` on an application, from the value on the argument. -/
theorem tower_app (s u : Tm) : tower (.app s u) =
    if s = .K ∨ s = .S ∨ s = .D ∨ s = .app .S s.arg then true
    else if s = .D1 ∨ s = .D2 then tower u else false := by
  cases s with
  | app a b => cases a <;> simp [tower]
  | _ => simp [tower]

@[local fun_prop] theorem primrec_tower {t : α → Tm} (ht : Primrec t) :
    Primrec fun a => tower (t a) := by
  have : Primrec₂ fun (_ : Unit) (t : Tm) => tower t :=
    primrec_tmRec (p := fun _ t => decide (code t < 6))
      (c := fun _ s _ _ b => if s = .K ∨ s = .S ∨ s = .D ∨ s = .app .S s.arg then true
        else if s = .D1 ∨ s = .D2 then b else false)
      (by fun_prop) (by fun_prop) (fun _ t => by
        cases t with
        | app s u => exact tower_app s u
        | fvar i => simp [tower, elim, code]
        | _ => simp [tower, elim, code])
  exact this.comp (Primrec.const ()) ht

theorem primrecPred_certP :
    PrimrecPred fun x : Tab × Tm × Tm => CertP x.1 x.2.1 x.2.2 := by
  have h₁ : Primrec fun x : Tab × Tm × Tm => List.range (code x.2.1 + 1) :=
    Primrec.list_range.comp (by fun_prop)
  have h₂ : PrimrecPred fun x : (Tab × Tm × Tm) × ℕ => Valid ConvRule (wt x.2).2 :=
    (primrecPred_valid primrecRel_convRule).comp (by fun_prop)
  have h₃ : Primrec fun x : ((Tab × Tm × Tm) × ℕ) × ℕ =>
      (lookB x.1.1.1 (code x.1.1.2.1))^[x.2] (wt x.1.2).1 := by
    refine Primrec.nat_iterate (by fun_prop) (by fun_prop)
      (h := fun (x : ((Tab × Tm × Tm) × ℕ) × ℕ) y => lookB x.1.1.1 (code x.1.1.2.1) y) ?_
    exact (by fun_prop : Primrec fun z : (((Tab × Tm × Tm) × ℕ) × ℕ) × Tm =>
      lookB z.1.1.1.1 (code z.1.1.1.2.1) z.2)
  unfold CertP
  refine .or (by primrec_pred) (primrecPred_exists h₁ (.and (.and h₂ (by primrec_pred)) ?_))
  exact primrecPred_exists (h₁.comp Primrec.fst) (primrecPred_eq h₃ (by fun_prop))

@[local fun_prop] theorem primrec_certB {l : α → Tab} {s t : α → Tm} (hl : Primrec l)
    (hs : Primrec s) (ht : Primrec t) : Primrec fun a => certB (l a) (s a) (t a) := by
  classical
  exact (primrecPred_certP.decide.comp (hl.pair (hs.pair ht))).of_eq fun a => by
    unfold certB; congr

@[local fun_prop] theorem primrec_rtB {s t : α → Tm} (hs : Primrec s) (ht : Primrec t) :
    Primrec fun a => rtB (s a) (t a) := by unfold rtB; fun_prop

@[local fun_prop] theorem primrec_pairB {l : α → Tab} {s t : α → Tm} (hl : Primrec l)
    (hs : Primrec s) (ht : Primrec t) :
    Primrec fun a => pairB (certB (l a)) (lookH (l a)) (lookO (l a)) (s a) (t a) := by
  unfold pairB; fun_prop

theorem primrec_appB {l : α → Tab} {s t : α → Tm} (hl : Primrec l)
    (hs : Primrec s) (ht : Primrec t) :
    Primrec fun a => appB (certB (l a)) (lookH (l a)) (lookO (l a)) (s a) (t a) := by
  unfold appB; fun_prop

theorem primrec_stepB {l : α → Tab} {r : α → Option Tm} {s t : α → Tm} (hl : Primrec l)
    (hr : Primrec r) (hs : Primrec s) (ht : Primrec t) :
    Primrec fun a => stepB (r a) (lookO (l a)) (s a) (t a) := by
  unfold stepB; fun_prop

end Auto

theorem primrec_entry : Primrec entry := by
  have h : Primrec fun l : Tab => hdB (certB l) (lookH l) (lookO l) (uncode l.length) :=
    primrec_elim (by fun_prop) (Primrec.const _)
      (primrec_appB Primrec.fst (by fun_prop) (by fun_prop))
  refine h.pair (primrec_elim (by fun_prop) (by fun_prop)
    (primrec_stepB Primrec.fst (h.comp Primrec.fst) (by fun_prop) (by fun_prop)))

theorem primrec_tab : Primrec tab := by
  have h : Primrec₂ fun (_ : ℕ) (x : ℕ × Tab) => x.2 ++ [entry x.2] := by
    have e : Primrec fun x : ℕ × ℕ × Tab => x.2.2 := by fun_prop
    exact Primrec.list_concat.comp e (primrec_entry.comp e)
  refine ((Primrec.nat_rec (f := fun _ : ℕ => ([] : Tab)) (Primrec.const []) h).comp
    (Primrec.const 0) Primrec.id).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id] at ih ⊢
    simp only [tab, ih]

/-- The strategy is primitive recursive. -/
theorem primitiveRecursive_one : PrimitiveRecursive (one cert) := by
  refine ⟨fun n => code (entry (tab n)).2, ?_, fun t => by simp only [entry_tab]⟩
  exact primrec_code (Primrec.snd.comp (primrec_entry.comp primrec_tab))

/-! ### The certificate is correct, and complete along the orbits -/

theorem cert_refl (V : Tm) : cert V V = true := cert_iff.2 (.inl rfl)

theorem sound_cert : Sound cert := by
  intro Y
  induction hn : code Y using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
    subst hn
    intro V h
    rcases cert_iff.1 h with rfl | ⟨w, -, ⟨hv, hw⟩, j, -, hj⟩
    · exact .refl _
    have hZ : Conv (wt w).1 V := Derives.sound ⟨_, hv, hw⟩
    have key : ∀ j, Conv (wt w).1 ((lookB (tab (code Y)) (code Y))^[j] (wt w).1) := by
      intro j
      induction j with
      | zero => exact .refl _
      | succ j ihj =>
        rw [Function.iterate_succ_apply']
        generalize (lookB (tab (code Y)) (code Y))^[j] (wt w).1 = x at ihj ⊢
        by_cases hx : code x < code Y
        · rw [lookB_tab hx]
          exact ihj.trans (conv_hd_one fun Y' V' h' => ih _ (h'.trans hx) Y' rfl V').2
        · rwa [lookB, ite_eq_right hx]
    have := key j
    rw [hj] at this
    exact this.symm.trans hZ

theorem clock_cert : Clock cert := by
  intro Z V hZ hinj
  obtain ⟨d, hd, hdV⟩ := Derives.of_conv hZ
  let w := Encodable.encode ((Z, d) : Wt)
  have hwt : wt w = (Z, d) := wt_encode _
  have hcode : Function.Injective code := Function.LeftInverse.injective uncode_code
  have hex : ∃ n, w ≤ code ((one cert)^[n] Z) := by
    by_contra hne
    simp only [not_exists, not_le] at hne
    exact Set.infinite_univ (((Set.finite_Iio w).preimage (hcode.comp hinj).injOn).subset
      fun n _ => hne n)
  classical
  let i := Nat.find hex
  have hi : w ≤ code ((one cert)^[i] Z) := Nat.find_spec hex
  have hlt : ∀ j < i, code ((one cert)^[j] Z) < w := fun j hj =>
    not_le.1 (Nat.find_min hex hj)
  have hiw : i ≤ w := by
    have := Finset.card_le_card_of_injOn (s := Finset.range i) (t := Finset.range w)
      (fun n => code ((one cert)^[n] Z))
      (fun j hj => Finset.mem_coe.2 (Finset.mem_range.2 (hlt j (Finset.mem_range.1 hj))))
      (hcode.comp hinj).injOn
    simpa using this
  refine ⟨i, cert_iff.2 (.inr ⟨w, by simpa using Nat.lt_succ_of_le hi, ?_, i,
    by simpa using Nat.lt_succ_of_le (hiw.trans hi), ?_⟩)⟩
  · rw [hwt]; exact ⟨hd, hdV⟩
  · have hpath : ∀ j ≤ i, (lookB (tab (code ((one cert)^[i] Z)))
        (code ((one cert)^[i] Z)))^[j] Z = (one cert)^[j] Z := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ihj =>
        rw [Function.iterate_succ_apply', ihj (by omega), Function.iterate_succ_apply',
          lookB_tab ((hlt j (by omega)).trans_le hi)]
    rw [hwt]; exact hpath i le_rfl

end Cert

/-- There is a correct certificate that certifies along every orbit without repetitions, is
reflexive, and makes the strategy primitive recursive. -/
theorem exists_cert : ∃ C : Tm → Tm → Bool,
    Sound C ∧ Clock C ∧ (∀ V, C V V = true) ∧ PrimitiveRecursive (one C) :=
  ⟨Cert.cert, Cert.sound_cert, Cert.clock_cert, Cert.cert_refl,
    Cert.primitiveRecursive_one⟩

end Strategy

end CLPair
