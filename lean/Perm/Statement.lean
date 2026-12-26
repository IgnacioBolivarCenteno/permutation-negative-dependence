import Perm.Defs
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Monotone.Basic

/-!
# The two statements

They are stated here as propositions, apart from the proofs; `Perm/Main.lean` proves them.
`IntervalStatement` is Theorem 1.2 of the paper, `Conjecture34` is Conjecture 3.4 of the source.
-/

namespace Perm

open Finset

open Classical in
/-- **Main statement, with counts.** Let `P` and `L` be disjoint sets of positions, and for `p ∈ P`
let `[l p, u p]` and `[l' p, u' p]` be closed intervals (infinite ends allowed) with
`l p ≤ l' p` and `u p ≤ u' p`. Write `E`, `E'` for the events that `X_p` lies in the lower,
respectively higher, interval for every `p ∈ P`. Then for every up-set `U`

  `#(E' ∩ {X_L ∈ U}) * #E ≤ #(E ∩ {X_L ∈ U}) * #E'`.

If both events are possible this is `P(X_L ∈ U | E') ≤ P(X_L ∈ U | E)`: the law of `X_L` given the
lower intervals is stochastically larger. If one of them is impossible, both sides are `0`. -/
def IntervalStatement : Prop :=
  ∀ (α : Type*) [LinearOrder α] (n : ℕ) (a : Fin n → α) (P L : Finset (Fin n)), Disjoint P L →
    ∀ (l l' : Fin n → WithBot α) (u u' : Fin n → WithTop α),
    (∀ p ∈ P, l p ≤ l' p) → (∀ p ∈ P, u p ≤ u' p) →
    ∀ U : Set (L → α), IsUpperSet U →
      #{σ ∈ intervalEvent a P l' u' | XOn a L σ ∈ U} * #(intervalEvent a P l u) ≤
        #{σ ∈ intervalEvent a P l u | XOn a L σ ∈ U} * #(intervalEvent a P l' u')

/-- **Conjecture 3.4 of the source.** `X` has the permutation distribution on the real numbers
`a_1, ..., a_n`; `I, J, K, L` are disjoint sets of indices. For every increasing `ψ`,

  `E[ψ(X_L) | X_I ≥ x_I, X_J ≤ x_J, X_K = x_K]`

is decreasing in `(x_I, x_J, x_K)`, on the set of thresholds for which the event is possible.
The order on the triple of thresholds is the coordinatewise one, so that this includes moving any
single coordinate and moving several at once. -/
def Conjecture34 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (I J K L : Finset (Fin n)),
    Disjoint I J → Disjoint I K → Disjoint J K → Disjoint I L → Disjoint J L → Disjoint K L →
    ∀ ψ : (L → ℝ) → ℝ, Monotone ψ →
      AntitoneOn
        (fun x : (I → ℝ) × (J → ℝ) × (K → ℝ) =>
          condMean (threeEvent a I J K x.1 x.2.1 x.2.2) (fun σ => ψ (XOn a L σ)))
        {x | (threeEvent a I J K x.1 x.2.1 x.2.2).Nonempty}

end Perm
