import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic

/-!
# Sums over all bijections, and removal of one position

`tot a Φ` is the sum of `Φ (a ∘ σ)` over all bijections `σ` from positions to labels.
Fixing `σ p = j` leaves a bijection from the other positions to the other labels.
-/

namespace Perm

set_option linter.unusedSectionVars false

open Finset

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The sum of `Φ (a ∘ σ)` over all bijections `σ` from the positions `ι` to the labels `κ`. -/
noncomputable def tot (a : κ → α) (Φ : (ι → α) → ℝ) : ℝ := ∑ σ : ι ≃ κ, Φ (a ∘ σ)

/-- The part of `tot a Φ` in which position `p` receives label `i`. -/
noncomputable def totAt (p : ι) (i : κ) (a : κ → α) (Φ : (ι → α) → ℝ) : ℝ :=
  ∑ σ : ι ≃ κ, if σ p = i then Φ (a ∘ σ) else 0

/-- Put the value `v` at position `p`, and the values `x` at the other positions. -/
def ext (p : ι) (v : α) (x : {i // i ≠ p} → α) : ι → α :=
  fun i => if h : i = p then v else x ⟨i, h⟩

@[simp] lemma ext_self (p : ι) (v : α) (x : {i // i ≠ p} → α) : ext p v x p = v := by
  simp [ext]

lemma ext_ne {p i : ι} (h : i ≠ p) (v : α) (x : {i // i ≠ p} → α) :
    ext p v x i = x ⟨i, h⟩ := by
  simp [ext, h]

/-- Extend a bijection of the other positions with the other labels by `p ↦ j`. -/
def glue (p : ι) (j : κ) (τ : {i // i ≠ p} ≃ {k // k ≠ j}) : ι ≃ κ :=
  (Equiv.optionSubtypeNe p).symm.trans ((Equiv.optionCongr τ).trans (Equiv.optionSubtypeNe j))

lemma glue_self (p : ι) (j : κ) (τ : {i // i ≠ p} ≃ {k // k ≠ j}) : glue p j τ p = j := by
  simp [glue]

lemma glue_ne {p i : ι} (h : i ≠ p) (j : κ) (τ : {i // i ≠ p} ≃ {k // k ≠ j}) :
    glue p j τ i = τ ⟨i, h⟩ := by
  simp [glue, Equiv.optionSubtypeNe_symm_of_ne h]

/-- Fixing `σ p = j` leaves the sum over the bijections of the remaining positions and labels. -/
lemma totAt_eq_tot (p : ι) (j : κ) (a : κ → α) (Φ : (ι → α) → ℝ) :
    totAt p j a Φ =
      tot (fun k : {k // k ≠ j} => a k) (fun x : {i // i ≠ p} → α => Φ (ext p (a j) x)) := by
  unfold totAt tot
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun τ _ => glue p j τ) ?_ ?_ ?_ ?_
  · intro τ _
    simp [glue_self]
  · intro τ _ τ' _ h
    ext ⟨i, hi⟩
    have := congrArg (fun e : ι ≃ κ => e i) h
    simpa [glue_ne hi] using this
  · intro σ hσ
    have hσ' : σ p = j := by simpa using hσ
    have key : ∀ i, i ≠ p ↔ σ i ≠ j := by
      intro i
      rw [← hσ', Ne, Ne, σ.injective.eq_iff]
    refine ⟨σ.subtypeEquiv key, Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : i = p
    · subst hi; rw [glue_self, hσ']
    · rw [glue_ne hi]; rfl
  · intro τ _
    change Φ (ext p (a j) fun i => a (τ i)) = Φ (a ∘ glue p j τ)
    congr 1
    funext i
    by_cases hi : i = p
    · subst hi; simp [glue_self]
    · simp [glue_ne hi, ext_ne hi]

/-- Relabelling: composing every bijection with a permutation of the labels changes nothing. -/
lemma totAt_swap (p : ι) (i j : κ) (a : κ → α) (Φ : (ι → α) → ℝ) :
    totAt p i a Φ = totAt p j (fun k => a (Equiv.swap i j k)) Φ := by
  unfold totAt
  refine Fintype.sum_equiv ((Equiv.refl ι).equivCongr (Equiv.swap i j)) _ _ ?_
  intro σ
  have h1 : (((Equiv.refl ι).equivCongr (Equiv.swap i j)) σ) p = Equiv.swap i j (σ p) := rfl
  have h2 : (Equiv.swap i j (σ p) = j) ↔ σ p = i := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have h3 : ((fun k => a (Equiv.swap i j k)) ∘ (((Equiv.refl ι).equivCongr (Equiv.swap i j)) σ))
      = a ∘ σ := by
    funext x
    change a (Equiv.swap i j (Equiv.swap i j (σ x))) = a (σ x)
    rw [Equiv.swap_apply_self]
  rw [h1, h3]
  simp only [h2]

/-- Split by the label that position `p` receives. -/
lemma tot_eq_sum_label (p : ι) (a : κ → α) (Φ : (ι → α) → ℝ) :
    tot a Φ = ∑ i : κ, totAt p i a Φ := by
  unfold tot totAt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp

/-- Split by the position that receives label `j`. -/
lemma tot_eq_sum_pos (j : κ) (a : κ → α) (Φ : (ι → α) → ℝ) :
    tot a Φ = ∑ p : ι, totAt p j a Φ := by
  unfold tot totAt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro p _ hp
    rw [ite_eq_right]
    intro h
    exact hp (by rw [← h, Equiv.symm_apply_apply])
  · simp

end Perm
