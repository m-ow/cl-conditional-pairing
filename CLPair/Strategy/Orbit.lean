module

public import CLPair.Strategy.OneStep

/-!
# The orbit of the strategy never repeats a term

* `ack`: the weight of an application with a label.
* `lab m f a`: the label of `f a`, positive if `f` is active. `wt m`: the weight of a term.
* `NStep.wt_lt`: the weight decreases with every step from a term with at most `m` leaves.
* `orbit_injective`.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

open Tm (mkPair mkFst mkSnd)

variable {C : Tm → Tm → Bool}

/-! ### The weight of an application -/

/-- The weight of an application with label `n`. -/
def ack : ℕ → ℕ → ℕ → ℕ
  | 0, a, c => a + c + 1
  | n + 1, 0, c => ack n c c + 1
  | n + 1, a + 1, c => ack n (ack (n + 1) a c) (ack (n + 1) a c) + 1

theorem lt_ack (n : ℕ) : ∀ a c : ℕ, a < ack n a c ∧ c < ack n a c := by
  induction n with
  | zero => intro a c; simp only [ack]; omega
  | succ n ih =>
    intro a c
    induction a with
    | zero => have := ih c c; simp only [ack]; omega
    | succ a iha => have := ih (ack (n + 1) a c) (ack (n + 1) a c); simp only [ack]; omega

theorem ack_lt_left (n a c : ℕ) : ack n a c < ack n (a + 1) c := by
  cases n with
  | zero => simp only [ack]; omega
  | succ n => rw [ack.eq_3]; have := lt_ack n (ack (n + 1) a c) (ack (n + 1) a c); omega

theorem ack_strictMono_left (n c : ℕ) : StrictMono fun a => ack n a c :=
  strictMono_nat_of_lt_succ fun a => ack_lt_left n a c

theorem ack_strictMono_right (n : ℕ) : ∀ a : ℕ, StrictMono fun c => ack n a c := by
  induction n with
  | zero => intro a c c' h; simp only [ack]; omega
  | succ n ih =>
    have two : ∀ {x y : ℕ}, x < y → ack n x x < ack n y y := fun {x y} h =>
      (ack_strictMono_left n x h).trans (ih y h)
    intro a
    induction a with
    | zero => intro c c' h; simpa only [ack, Nat.add_lt_add_iff_right] using two h
    | succ a iha => intro c c' h; simpa only [ack, Nat.add_lt_add_iff_right] using two (iha h)

theorem ack_mono (n : ℕ) {a a' c c' : ℕ} (h : a ≤ a') (h' : c ≤ c') : ack n a c ≤ ack n a' c' :=
  ((ack_strictMono_left n c).monotone h).trans ((ack_strictMono_right n a').monotone h')

theorem ack_succ (n a c : ℕ) : ack n a c ≤ ack (n + 1) a c := by
  cases a with
  | zero =>
    rw [ack.eq_2]
    exact (ack_mono n (Nat.zero_le c) le_rfl).trans (Nat.le_succ _)
  | succ a =>
    have := lt_ack (n + 1) a c
    rw [ack.eq_3]
    exact (ack_mono n this.1 this.2.le).trans (Nat.le_succ _)

theorem ack_mono_label {n n' : ℕ} (h : n ≤ n') (a c : ℕ) : ack n a c ≤ ack n' a c :=
  monotone_nat_of_le_succ (f := fun n => ack n a c) (fun n => ack_succ n a c) h

/-- The rule of `S` decreases the weight. -/
theorem ack_S {k p q r x y z A : ℕ} (hx : x < A) (hy : y < A) (hp : p ≤ k + 1) (hq : q ≤ k + 1)
    (hr : r ≤ k) : ack r (ack p x z) (ack q y z) < ack (k + 1) A z := by
  obtain ⟨A, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
  rw [ack.eq_3]
  exact Nat.lt_succ_of_le ((ack_mono_label hr _ _).trans (ack_mono k
    ((ack_mono_label hp _ _).trans (ack_mono _ (by omega) le_rfl))
    ((ack_mono_label hq _ _).trans (ack_mono _ (by omega) le_rfl))))

/-! ### The weight of a term -/

open Classical in
/-- The label of `f a`. -/
noncomputable def lab (m : ℕ) (f a : Tm) : ℕ := if Active f then m + 1 - leaves a else 0

/-- The weight. -/
noncomputable def wt (m : ℕ) : Tm → ℕ
  | .app f a => ack (lab m f a) (wt m f) (wt m a)
  | _ => 0

theorem lab_le (m : ℕ) (f a : Tm) : lab m f a ≤ m + 1 - leaves a := by
  unfold lab; split_ifs <;> omega

theorem lab_red {m : ℕ} {f f' : Tm} (h : Red f f') (a : Tm) : lab m f' a ≤ lab m f a := by
  by_cases h' : Active f'
  · simp [lab, h', h'.of_red h]
  · simp [lab, h']

theorem wt_left (m : ℕ) (f a : Tm) : wt m f < wt m (.app f a) := (lt_ack _ _ _).1
theorem wt_right (m : ℕ) (f a : Tm) : wt m a < wt m (.app f a) := (lt_ack _ _ _).2

theorem NStep.wt_lt {m : ℕ} {t t' : Tm} (h : NStep t t') (hm : leaves t ≤ m) :
    wt m t' < wt m t := by
  induction h with
  | I => exact wt_right _ _ _
  | K => exact (wt_right _ _ _).trans (wt_left _ _ _)
  | S x y z =>
    simp only [leaves] at hm
    have hy := leaves_pos y
    have e : lab m (.app (.app .S x) y) z = m - leaves z + 1 := by
      rw [lab, ite_eq_left ⟨x, y, .refl⟩]; omega
    have h₁ := lab_le m x z
    have h₂ := lab_le m y z
    have h₃ := lab_le m (.app x z) (.app y z)
    simp only [leaves] at h₃
    have k := ack_S (k := m - leaves z) (z := wt m z)
      ((wt_right m .S x).trans (wt_left m (.app .S x) y)) (wt_right m (.app .S x) y)
      (p := lab m x z) (q := lab m y z) (r := lab m (.app x z) (.app y z))
      (by omega) (by omega) (by omega)
    rw [← e] at k
    exact k
  | fst => exact (wt_right _ _ _).trans ((wt_left _ _ _).trans (wt_right _ _ _))
  | snd => exact (wt_right _ _ _).trans (wt_right _ _ _)
  | spL => exact (wt_right _ _ _).trans ((wt_right _ _ _).trans (wt_left _ _ _))
  | spR => exact (wt_right _ _ _).trans (wt_right _ _ _)
  | appL u h ih =>
    simp only [leaves] at hm
    exact (ack_mono_label (lab_red h.red u) _ _).trans_lt
      (ack_strictMono_left _ _ (ih (by omega)))
  | @appR t u u' ha _ ih =>
    simp only [leaves] at hm
    simp only [wt, lab, ite_eq_right ha]
    exact ack_strictMono_right _ _ (ih (by omega))

/-! ### The orbit -/

/-- **The orbit of the strategy never repeats a term**, unless it reaches a normal form. -/
theorem orbit_injective (hC : Sound C) {t : Tm}
    (h : ∀ n, ¬ Normal ((one C)^[n] t)) : Function.Injective fun n : ℕ => (one C)^[n] t := by
  suffices key : ∀ i j, i < j → (one C)^[i] t ≠ (one C)^[j] t by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (key i j h), h, absurd e.symm (key j i h)]
  intro i j hij e
  let m := (Finset.range j).sup fun n => leaves ((one C)^[n] t)
  have step : ∀ n < j, wt m ((one C)^[n + 1] t) < wt m ((one C)^[n] t) := fun n hn => by
    rw [Function.iterate_succ_apply']
    exact (one_nstep hC (h n)).wt_lt
      (Finset.le_sup (f := fun n => leaves ((one C)^[n] t)) (Finset.mem_range.2 hn))
  have dec : ∀ d, i + d + 1 ≤ j → wt m ((one C)^[i + d + 1] t) < wt m ((one C)^[i] t) := by
    intro d
    induction d with
    | zero => intro hd; exact step i (by omega)
    | succ d ih => intro hd; exact (step (i + d + 1) (by omega)).trans (ih (by omega))
  have := dec (j - i - 1) (by omega)
  rw [show i + (j - i - 1) + 1 = j by omega] at this
  exact this.ne (congrArg (wt m) e.symm)

end Strategy

end CLPair
