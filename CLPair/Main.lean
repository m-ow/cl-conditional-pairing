module

public import CLPair.Strategy.Certificate
public import CLPair.Strategy.Reach

/-!
# Combinatory logic with conditional rules for surjective pairing

`confluence`: the system is confluent. `effectiveStrategy`: it has an effective normalizing strategy
that makes one step at a time.

## Outline

*Confluence.* Two terms are compared by reducing each of them at its head only. If one of them
arrives at a pair and the other does not, the components of the pair are compared with the
projections of the other term.

* `Idx.cm_of_conv`: this comparison is transitive, so it contains the conversion;
* `Idx.Cmp.join`: two terms that compare have a common reduct.

*Strategy.* `Strategy.one C` evaluates at the head. To collapse `D(D1 X)(D2 Y)` it needs to know
that `X = Y`; it looks only for derivations of a size bounded by the current term (the certificate
`C`), and if there is none it makes a step in `Y` or in `X`.

* `Strategy.orbit_injective`: the orbit of a term without normal form never repeats a term, so the
  bound grows and a derivation, if there is one, is found;
* `Strategy.exists_cert`: such a certificate exists, and the strategy is primitive recursive;
* `Strategy.reaches`: the orbit of a term with a normal form reaches a normal form.
-/

@[expose] public section

set_option autoImplicit false

namespace CLPair

/-- **Confluence.** -/
theorem confluence : Confluence := fun _ _ _ h h' =>
  common_reduct ((reds_conv h).symm.trans (reds_conv h'))

namespace Strategy

theorem reds_orbit {C : Tm → Tm → Bool} (hC : Sound C) (M : Tm) (n : ℕ) :
    Reds M ((one C)^[n] M) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : Normal ((one C)^[n] M)
    · rw [one_normal h]; exact ih
    · exact ih.tail (one_step hC h)

end Strategy

open Strategy in
/-- **There is an effective normalizing strategy that makes one step at a time.** It is primitive
recursive. -/
theorem effectiveStrategy : EffectiveStrategy := by
  obtain ⟨C, hC, hK, hR, hE⟩ := exists_cert
  refine ⟨one C, hE, fun M h => one_normal h, fun M h => one_step hC h, fun M N hMN hN => ?_⟩
  obtain ⟨n, hn⟩ := reaches hC hK (fun V _ => hR V) (reds_conv hMN) hN
  exact ⟨n, hn.eq_of_conv hN ((reds_conv (reds_orbit hC M n)).symm.trans (reds_conv hMN))⟩

end CLPair
