import Perm.Main
import Perm.Probability

/-!
# Conditioning in a permutation distribution: the theorems, written out

`X_i = a (σ i)`, where `σ` is a uniformly random permutation of the indices `Fin n = {0, ..., n-1}`.
The statements below use only Mathlib's own definitions and `Perm.uniformPerm n`, which is
`uniformOn Set.univ`, the uniform probability measure on the permutations of `Fin n`.
-/

open MeasureTheory ProbabilityTheory Finset

/-- **Conjecture 3.4** of Su, Zou and Hu (arXiv 2505.01971v2): for pairwise disjoint `I, J, K, L` and
increasing `ψ`, the conditional expectation of `ψ(X_L)` given `X_I ≥ x_I, X_J ≤ x_J, X_K = x_K` is
decreasing in `(x_I, x_J, x_K)`, over all thresholds for which the condition has positive
probability. -/
theorem conjecture_3_4_written_out (n : ℕ) (a : Fin n → ℝ) (I J K L : Finset (Fin n))
    (hIJ : Disjoint I J) (hIK : Disjoint I K) (hJK : Disjoint J K)
    (hIL : Disjoint I L) (hJL : Disjoint J L) (hKL : Disjoint K L)
    (ψ : (L → ℝ) → ℝ) (hψ : Monotone ψ) :
    AntitoneOn
      (fun x : (I → ℝ) × (J → ℝ) × (K → ℝ) =>
        ∫ σ, ψ (fun i => a (σ i)) ∂(Perm.uniformPerm n)[|{σ | (∀ i : I, x.1 i ≤ a (σ i)) ∧
          (∀ j : J, a (σ j) ≤ x.2.1 j) ∧ ∀ k : K, a (σ k) = x.2.2 k}])
      {x | 0 < Perm.uniformPerm n {σ | (∀ i : I, x.1 i ≤ a (σ i)) ∧
          (∀ j : J, a (σ j) ≤ x.2.1 j) ∧ ∀ k : K, a (σ k) = x.2.2 k}} :=
  Perm.conjecture_3_4_probability a I J K L hIJ hIK hJK hIL hJL hKL ψ hψ

open Classical in
/-- **The interval theorem**, with numbers of permutations: if `E` is the event that `X_p` lies in
`[l p, u p]` for all `p ∈ P`, and `E'` the same for the higher intervals `[l' p, u' p]`, then
`#(E' ∩ {X_L ∈ U}) * #E ≤ #(E ∩ {X_L ∈ U}) * #E'` for every up-set `U`. -/
theorem interval_theorem_written_out (n : ℕ) (a : Fin n → ℝ) (P L : Finset (Fin n))
    (hPL : Disjoint P L) (l l' : Fin n → WithBot ℝ) (u u' : Fin n → WithTop ℝ)
    (hl : ∀ p ∈ P, l p ≤ l' p) (hu : ∀ p ∈ P, u p ≤ u' p)
    (U : Set (L → ℝ)) (hU : IsUpperSet U) :
    #{σ : Equiv.Perm (Fin n) | (∀ p ∈ P, l' p ≤ (a (σ p) : WithBot ℝ) ∧ (a (σ p) : WithTop ℝ) ≤ u' p) ∧
        (fun i : L => a (σ i)) ∈ U} *
      #{σ : Equiv.Perm (Fin n) | ∀ p ∈ P, l p ≤ (a (σ p) : WithBot ℝ) ∧ (a (σ p) : WithTop ℝ) ≤ u p} ≤
    #{σ : Equiv.Perm (Fin n) | (∀ p ∈ P, l p ≤ (a (σ p) : WithBot ℝ) ∧ (a (σ p) : WithTop ℝ) ≤ u p) ∧
        (fun i : L => a (σ i)) ∈ U} *
      #{σ : Equiv.Perm (Fin n) | ∀ p ∈ P, l' p ≤ (a (σ p) : WithBot ℝ) ∧ (a (σ p) : WithTop ℝ) ≤ u' p} := by
  have h := Perm.interval_theorem a P L hPL l l' u u' hl hu U hU
  unfold Perm.intervalEvent at h
  rw [Finset.filter_filter, Finset.filter_filter] at h
  convert h using 3 <;>
  · ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl

#print axioms conjecture_3_4_written_out
#print axioms interval_theorem_written_out
#print axioms Perm.conjecture34_holds
#print axioms Perm.intervalStatement_holds
#print axioms Perm.interval_condMean
