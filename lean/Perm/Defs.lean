import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.WithBot
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Definitions: the permutation distribution and its conditional laws

Source: Su, Zou, Hu, "Negative dependence in knockout tournaments", arXiv 2505.01971v2.

`X = (X_1, ..., X_n)` has the *permutation distribution* on the list `a_1, ..., a_n` (repeats
allowed) if it is a uniformly random rearrangement of the list. The probability space is the set
of all `n!` permutations `σ` of the indices, each with the same weight, and `X_i = a (σ i)`.
An event is a finite set `E` of permutations; it has positive probability if it is not empty.
Indices run over `Fin n = {0, ..., n-1}`.
-/

namespace Perm

open Finset

variable {n : ℕ} {α : Type*}

/-- The random vector: `X a σ i` is the value at position `i` when the permutation is `σ`. -/
def X (a : Fin n → α) (σ : Equiv.Perm (Fin n)) : Fin n → α := fun i => a (σ i)

/-- The part `X_L` of the random vector at the positions of `L`. -/
def XOn (a : Fin n → α) (L : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : L → α :=
  fun i => X a σ i

/-- The event `l p ≤ X_p ≤ u p` for all `p ∈ P`: one closed interval for each position of `P`.
The lower end may be `⊥` (minus infinity) and the upper end may be `⊤` (plus infinity). -/
def intervalEvent [LinearOrder α] (a : Fin n → α) (P : Finset (Fin n))
    (l : Fin n → WithBot α) (u : Fin n → WithTop α) : Finset (Equiv.Perm (Fin n)) :=
  {σ | ∀ p ∈ P, l p ≤ ((X a σ p : α) : WithBot α) ∧ ((X a σ p : α) : WithTop α) ≤ u p}

/-- The event of Conjecture 3.4: `X_I ≥ x_I`, `X_J ≤ x_J` and `X_K = x_K`, coordinate by
coordinate. -/
def threeEvent [LinearOrder α] (a : Fin n → α) (I J K : Finset (Fin n))
    (xI : I → α) (xJ : J → α) (xK : K → α) : Finset (Equiv.Perm (Fin n)) :=
  {σ | (∀ i : I, xI i ≤ X a σ i) ∧ (∀ j : J, X a σ j ≤ xJ j) ∧ ∀ k : K, X a σ k = xK k}

/-- The conditional expectation `E[g | E]` of a random variable `g` given an event `E`: the
average of `g` over the permutations in `E` (`0` by convention if `E` is empty; every statement
about it assumes that `E` is not empty). -/
noncomputable def condMean (E : Finset (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ σ ∈ E, g σ) / (#E : ℝ)

/-! ### Sanity checks -/

/-- Unconditioned: all `3! = 6` permutations. -/
example : #(intervalEvent ![1, 2, 3] ∅ (fun _ => ⊥) (fun _ => ⊤)) = 6 := by decide

/-- `X_0 ≥ 2` for the list `1, 2, 3`: four permutations; infinite upper end. -/
example : #(intervalEvent ![1, 2, 3] {0} (fun _ => ((2 : ℕ) : WithBot ℕ)) (fun _ => ⊤)) = 4 := by
  decide

/-- `1 ≤ X_0 ≤ 2` and `2 ≤ X_1 ≤ 2`: only `X = (1, 2, 3)`. -/
example : intervalEvent ![1, 2, 3] {0, 1} ![((1 : ℕ) : WithBot ℕ), ((2 : ℕ) : WithBot ℕ), ⊥]
    ![((2 : ℕ) : WithTop ℕ), ((2 : ℕ) : WithTop ℕ), ⊤] = {1} := by decide

/-- Repeated values are counted with their labels: `X_0 = 1` for the list `1, 1, 2` has
probability `4/6`. -/
example : #(intervalEvent ![1, 1, 2] {0} (fun _ => ((1 : ℕ) : WithBot ℕ))
    (fun _ => ((1 : ℕ) : WithTop ℕ))) = 4 := by decide

/-- The three kinds of condition together, for the list `1, 2, 3, 4`: `X_0 ≥ 2`, `X_1 ≤ 3`,
`X_2 = 1` leaves `(2,3,1,4), (3,2,1,4), (4,2,1,3), (4,3,1,2)`. -/
example : #(threeEvent ![1, 2, 3, 4] {0} {1} {2} (fun _ => 2) (fun _ => 3) (fun _ => 1)) = 4 := by
  decide

/-- An impossible event: `X_0 = 2` and `X_1 = 2` for distinct values. -/
example : threeEvent ![1, 2, 3] ∅ ∅ {0, 1} (fun _ => 2) (fun _ => 2) (fun _ => 2) = ∅ := by
  decide

/-- The sum of `X_1` over the event `X_0 ≥ 1, 2, 3`: the averages are `12/6 > 7/4 > 3/2`, and so
the conditional mean decreases in the threshold. -/
example : let E := fun x : ℕ => threeEvent ![1, 2, 3] {0} ∅ ∅ (fun _ => x) (fun _ => 0) (fun _ => 0)
    (∑ σ ∈ E 1, X ![1, 2, 3] σ 1, #(E 1)) = (12, 6) ∧
    (∑ σ ∈ E 2, X ![1, 2, 3] σ 1, #(E 2)) = (7, 4) ∧
    (∑ σ ∈ E 3, X ![1, 2, 3] σ 1, #(E 3)) = (3, 2) := by decide

end Perm
