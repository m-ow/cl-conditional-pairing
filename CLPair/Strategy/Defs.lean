module

public import CLPair.Strategy.Normal

/-!
# A one-step strategy, relative to a certificate

`C Y V` is any decidable certificate for `Y = V`. `hd C t` is the step of the evaluation of `t`, or
`none`; `one C t` is the strategy. On a pair `D(D1 V)b` with `V = π_v f`, `f` functional, it waits:
it works inside `b` (or `V`) until `b` is `D2 Y` and `Y = V` is certified.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

namespace Strategy

open Tm

/-- The number of leaves. -/
def leaves : Tm → ℕ
  | .app t u => leaves t + leaves u
  | _ => 1

theorem leaves_pos (t : Tm) : 0 < leaves t := by
  induction t with
  | app t u iht _ => simp only [leaves]; omega
  | _ => simp [leaves]

/-- The unconditional rules, at the root. -/
def rt : Tm → Option Tm
  | .app .I x => some x
  | .app (.app .K x) _ => some x
  | .app (.app (.app .S x) y) z => some (.app (.app x z) (.app y z))
  | .app .D1 (.app (.app .D x) _) => some x
  | .app .D2 (.app (.app .D _) y) => some y
  | _ => none

/-- `π_v f` with `f` functional. -/
def tower : Tm → Bool
  | .fvar _ => false
  | .app .K _ => true
  | .app .S _ => true
  | .app (.app .S _) _ => true
  | .app .D _ => true
  | .app .D1 t => tower t
  | .app .D2 t => tower t
  | .app _ _ => false
  | _ => true

/-- Is the condition of `D(D1 V)b` certified? If so, the result of the collapse. -/
def certd (C : Tm → Tm → Bool) (V : Tm) : Tm → Option Tm
  | .app .D2 Y =>
    if nfb Y then (if C V Y then some Y else none) else (if C Y V then some V else none)
  | _ => none

/-- `b` is `D2 Y` with `Y` not normal. -/
def sndNotNf : Tm → Bool
  | .app .D2 Y => !nfb Y
  | _ => false

/-- `b` is `D2 Y` with `Y` normal. -/
def sndNf : Tm → Bool
  | .app .D2 Y => nfb Y
  | _ => false

mutual

/-- The step of the evaluation, or `none`. -/
def hd (C : Tm → Tm → Bool) : Tm → Option Tm
  | .app (.app .D a) b =>
    match hd C a with
    | some a' => some (mkPair a' b)
    | none =>
      match a with
      | .app .D1 V =>
        if tower V then
          match certd C V b with
          | some r => some r
          | none =>
            if (hd C b).isSome || sndNotNf b then some (mkPair (mkFst V) (one C b))
            else if sndNf b && !nfb V then some (mkPair (mkFst (one C V)) b)
            else none
        else none
      | _ => none
  | .app f g =>
    match rt (.app f g) with
    | some r => some r
    | none =>
      if f = .D1 ∨ f = .D2 then (hd C g).map (.app f ·) else (hd C f).map (.app · g)
  | _ => none
termination_by t => (leaves t, 0)
decreasing_by
  all_goals simp only [leaves, Prod.lex_def]
  all_goals first
    | (have := leaves_pos a; have := leaves_pos b; omega)
    | (have := leaves_pos V; have := leaves_pos b; omega)
    | (have := leaves_pos f; have := leaves_pos g; omega)

/-- **The strategy**, relative to the certificate `C`. -/
def one (C : Tm → Tm → Bool) : Tm → Tm
  | .app f g =>
    if nfb (.app f g) then .app f g
    else
      match hd C (.app f g) with
      | some r => r
      | none =>
        if !nfb f then .app (one C f) g
        else if !nfb g then .app f (one C g)
        else
          match f with
          | .app .D (.app .D1 X) => X
          | _ => .app f g
  | t => t
termination_by t => (leaves t, 1)
decreasing_by
  · exact Prod.Lex.right _ Nat.zero_lt_one
  · have := leaves_pos g
    exact Prod.Lex.left _ _ (by simp only [leaves]; omega)
  · have := leaves_pos f
    exact Prod.Lex.left _ _ (by simp only [leaves]; omega)

end

/-- `C` certifies only convertible terms. -/
def Sound (C : Tm → Tm → Bool) : Prop := ∀ Y V, C Y V = true → Conv Y V

/-- Along the orbit of a term `Z` equal to `V` that never repeats a term, `C` certifies at some
point that the current term equals `V`. -/
def Clock (C : Tm → Tm → Bool) : Prop :=
  ∀ Z V, Conv Z V → Function.Injective (fun n : ℕ => (one C)^[n] Z) →
    ∃ n, C ((one C)^[n] Z) V = true

end Strategy

end CLPair
