import Perm.Main
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Conjecture 3.4 with Mathlib's conditional probability

The averages `condMean` of `Perm/Defs.lean` are the conditional expectations of Mathlib: integrals
against `P[|E]`, where `P` is the uniform probability measure on the permutations of the indices.
-/

namespace Perm

open Finset MeasureTheory ProbabilityTheory

variable {n : ℕ}

/-- Every set of permutations is an event. -/
instance : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

instance : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- The uniform probability measure on the `n!` permutations of the indices. -/
noncomputable def uniformPerm (n : ℕ) : Measure (Equiv.Perm (Fin n)) := uniformOn Set.univ

instance : IsProbabilityMeasure (uniformPerm n) := by
  unfold uniformPerm
  infer_instance

/-- An event has positive probability exactly if it is not empty. -/
lemma uniformPerm_pos_iff (E : Finset (Equiv.Perm (Fin n))) :
    0 < uniformPerm n (E : Set (Equiv.Perm (Fin n))) ↔ E.Nonempty := by
  rw [pos_iff_ne_zero, uniformPerm, Ne, uniformOn_eq_zero_iff Set.finite_univ, Set.univ_inter,
    Finset.coe_eq_empty, Finset.nonempty_iff_ne_empty]

/-- Mathlib's conditional expectation given an event is the average over the event. -/
theorem integral_cond_eq_condMean (E : Finset (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n) → ℝ) :
    ∫ σ, g σ ∂(uniformPerm n)[|(E : Set (Equiv.Perm (Fin n)))] = condMean E g := by
  have h : (uniformPerm n)[|(E : Set (Equiv.Perm (Fin n)))] =
      uniformOn (E : Set (Equiv.Perm (Fin n))) := by
    unfold uniformPerm uniformOn
    rw [cond_cond_eq_cond_inter' MeasurableSet.univ E.measurableSet, Set.univ_inter]
    exact (Measure.count_apply_lt_top.2 Set.finite_univ).ne
  have : IsFiniteMeasure (uniformOn (E : Set (Equiv.Perm (Fin n)))) := by
    rw [← h]
    infer_instance
  rw [h, integral_fintype .of_finite]
  have h1 : ∀ σ : Equiv.Perm (Fin n), (uniformOn (E : Set (Equiv.Perm (Fin n)))).real {σ} • g σ =
      if σ ∈ E then g σ / (#E : ℝ) else 0 := by
    intro σ
    have h2 : uniformOn (E : Set (Equiv.Perm (Fin n))) {σ} = #(E ∩ {σ}) / #E := by
      rw [← Finset.coe_singleton, uniformOn_apply_finset]
    rw [Measure.real, h2]
    split_ifs with hσ
    · rw [Finset.inter_singleton_of_mem hσ]
      simp [div_eq_inv_mul]
    · rw [Finset.inter_singleton_of_notMem hσ]
      simp
  simp only [h1]
  rw [Finset.sum_ite_mem, Finset.univ_inter, condMean, Finset.sum_div]

/-- **Conjecture 3.4 in Mathlib's language**: under the uniform measure on permutations, with
`X_i = a (σ i)`, the conditional expectation of `ψ(X_L)` given
`X_I ≥ x_I, X_J ≤ x_J, X_K = x_K` is decreasing in `(x_I, x_J, x_K)`, over all thresholds for
which the event has positive probability. -/
theorem conjecture_3_4_probability (a : Fin n → ℝ) (I J K L : Finset (Fin n))
    (hIJ : Disjoint I J) (hIK : Disjoint I K) (hJK : Disjoint J K)
    (hIL : Disjoint I L) (hJL : Disjoint J L) (hKL : Disjoint K L)
    (ψ : (L → ℝ) → ℝ) (hψ : Monotone ψ) :
    AntitoneOn
      (fun x : (I → ℝ) × (J → ℝ) × (K → ℝ) =>
        ∫ σ, ψ (fun i => a (σ i)) ∂(uniformPerm n)[|{σ | (∀ i : I, x.1 i ≤ a (σ i)) ∧
          (∀ j : J, a (σ j) ≤ x.2.1 j) ∧ ∀ k : K, a (σ k) = x.2.2 k}])
      {x | 0 < uniformPerm n {σ | (∀ i : I, x.1 i ≤ a (σ i)) ∧
          (∀ j : J, a (σ j) ≤ x.2.1 j) ∧ ∀ k : K, a (σ k) = x.2.2 k}} := by
  have hE : ∀ x : (I → ℝ) × (J → ℝ) × (K → ℝ),
      {σ : Equiv.Perm (Fin n) | (∀ i : I, x.1 i ≤ a (σ i)) ∧ (∀ j : J, a (σ j) ≤ x.2.1 j) ∧
        ∀ k : K, a (σ k) = x.2.2 k} = (threeEvent a I J K x.1 x.2.1 x.2.2 : Set _) := by
    intro x
    ext σ
    simp [threeEvent, X]
  have h := conjecture_3_4 a I J K L hIJ hIK hJK hIL hJL hKL ψ hψ
  intro x hx y hy hxy
  simp only [hE, Set.mem_ofPred_eq, uniformPerm_pos_iff] at hx hy
  have := h hx hy hxy
  simp only [hE]
  rw [integral_cond_eq_condMean, integral_cond_eq_condMean]
  exact this

end Perm
