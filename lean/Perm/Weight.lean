import Perm.Glue
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weight of an arrangement: "all conditions hold, and then `f`"

`wt P B f x` is `f x` if `x p ∈ B p` for every constrained position `p ∈ P`, and `0` otherwise.
Removing a constrained position `p` that has received the value `v ∈ B p` leaves a weight of the
same form on the remaining positions.
-/

namespace Perm

set_option linter.unusedSectionVars false

open Finset

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [LinearOrder α]

open Classical in
/-- `f x` if the condition `x p ∈ B p` holds at every `p ∈ P`, and `0` otherwise. -/
noncomputable def wt (P : Finset ι) (B : ι → Set α) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  if ∀ p ∈ P, x p ∈ B p then f x else 0

/-- `f` is increasing in the coordinates outside `P` and does not depend on those in `P`. -/
def MonoOff (P : Finset ι) (f : (ι → α) → ℝ) : Prop :=
  ∀ x y : ι → α, (∀ i, i ∉ P → x i ≤ y i) → f x ≤ f y

lemma MonoOff.one (P : Finset ι) : MonoOff P (fun _ : ι → α => (1 : ℝ)) := fun _ _ _ => le_rfl

lemma MonoOff.congr {P : Finset ι} {f : (ι → α) → ℝ} (hf : MonoOff P f) {x y : ι → α}
    (h : ∀ i, i ∉ P → x i = y i) : f x = f y :=
  le_antisymm (hf x y fun i hi => (h i hi).le) (hf y x fun i hi => (h i hi).ge)

lemma wt_nonneg {P : Finset ι} {B : ι → Set α} {f : (ι → α) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : ι → α) : 0 ≤ wt P B f x := by
  unfold wt
  split_ifs
  · exact hf x
  · exact le_rfl

/-- The constrained positions that remain after `p` is removed. -/
def rest (P : Finset ι) (p : ι) : Finset {i // i ≠ p} := P.subtype (· ≠ p)

lemma mem_rest {P : Finset ι} {p : ι} {i : {i // i ≠ p}} : i ∈ rest P p ↔ i.1 ∈ P := by
  simp [rest]

lemma card_rest {P : Finset ι} {p : ι} (hp : p ∈ P) : (rest P p).card + 1 = P.card := by
  have h : P.filter (· ≠ p) = P.erase p := by
    ext i
    simp [and_comm]
  rw [rest, Finset.card_subtype, h, Finset.card_erase_add_one hp]

lemma MonoOff.ext {P : Finset ι} {f : (ι → α) → ℝ} (hf : MonoOff P f) {p : ι} (hp : p ∈ P)
    (v : α) : MonoOff (rest P p) (fun x => f (ext p v x)) := by
  intro x y h
  refine hf _ _ fun i hi => ?_
  have hip : i ≠ p := fun h => hi (h ▸ hp)
  rw [ext_ne hip, ext_ne hip]
  exact h _ fun hc => hi (mem_rest.1 hc)

/-- The weight when `p` has the value `v`, the condition at `p` being ignored. -/
lemma wt_erase_ext {P : Finset ι} (B : ι → Set α) (f : (ι → α) → ℝ) (p : ι) (v : α)
    (x : {i // i ≠ p} → α) :
    wt (P.erase p) B f (ext p v x) =
      wt (rest P p) (fun i => B i.1) (fun x => f (ext p v x)) x := by
  unfold wt
  have h : (∀ q ∈ P.erase p, ext p v x q ∈ B q) ↔ ∀ i ∈ rest P p, x i ∈ B i.1 := by
    constructor
    · intro h i hi
      have := h i.1 (Finset.mem_erase.2 ⟨i.2, mem_rest.1 hi⟩)
      rwa [ext_ne i.2] at this
    · intro h q hq
      have hq' := Finset.mem_erase.1 hq
      rw [ext_ne hq'.1]
      exact h ⟨q, hq'.1⟩ (mem_rest.2 hq'.2)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h2) h1
  · rfl

/-- The weighted sum over the arrangements in which position `p` receives label `i`; the
condition at `p` itself is ignored. -/
noncomputable def cof (P : Finset ι) (B : ι → Set α) (f : (ι → α) → ℝ) (p : ι) (i : κ)
    (a : κ → α) : ℝ := totAt p i a (wt (P.erase p) B f)

open Classical in
/-- The condition at `p` separates from the other conditions. -/
lemma totAt_wt {P : Finset ι} (B : ι → Set α) (f : (ι → α) → ℝ) {p : ι} (hp : p ∈ P) (i : κ)
    (a : κ → α) : totAt p i a (wt P B f) = if a i ∈ B p then cof P B f p i a else 0 := by
  unfold cof totAt
  split_ifs with h
  · refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · unfold wt
      have : (∀ q ∈ P, (a ∘ σ) q ∈ B q) ↔ ∀ q ∈ P.erase p, (a ∘ σ) q ∈ B q := by
        constructor
        · exact fun h q hq => h q (Finset.mem_of_mem_erase hq)
        · intro h' q hq
          by_cases hqp : q = p
          · subst hqp
            simpa [hσ] using h
          · exact h' q (Finset.mem_erase.2 ⟨hqp, hq⟩)
      simp only [this]
    · rfl
  · refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · unfold wt
      rw [ite_eq_right]
      intro h'
      exact h (by simpa [hσ] using h' p hp)
    · rfl

/-- After removal of `p`, `cof` is a full weighted sum over the remaining positions and labels.
The label `j` is the one that is taken away; the value `a j` moves to the label `i`. -/
lemma cof_eq_tot {P : Finset ι} (B : ι → Set α) {f : (ι → α) → ℝ} (hf : MonoOff P f) {p : ι}
    (hp : p ∈ P) (d : α) (i j : κ) (a : κ → α) :
    cof P B f p i a =
      tot (fun k : {k // k ≠ j} => a (Equiv.swap i j k))
        (wt (rest P p) (fun i => B i.1) (fun x => f (ext p d x))) := by
  unfold cof
  rw [totAt_swap p i j, totAt_eq_tot]
  congr 1
  funext x
  rw [wt_erase_ext]
  have : (fun x => f (ext p (a (Equiv.swap i j j)) x)) = fun x => f (ext p d x) := by
    funext y
    refine hf.congr fun q hq => ?_
    have hqp : q ≠ p := fun h => hq (h ▸ hp)
    rw [ext_ne hqp, ext_ne hqp]
  rw [this]

end Perm
