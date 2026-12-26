import Perm.Weight
import Perm.Algebra

/-!
# Raising one value (Lemma 2.2 of the paper)

If the value of one label `j` goes up, the values at the free positions go up stochastically.
The inequality is between products of sums, so that no event has to be possible.
-/

namespace Perm

set_option linter.unusedSectionVars false

open Finset

lemma tot_nonneg {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Φ : (ι → α) → ℝ} (h : ∀ x, 0 ≤ Φ x) (a : κ → α) : 0 ≤ tot a Φ :=
  Finset.sum_nonneg fun _ _ => h _

lemma totAt_nonneg {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Φ : (ι → α) → ℝ} (h : ∀ x, 0 ≤ Φ x) (p : ι) (i : κ) (a : κ → α) : 0 ≤ totAt p i a Φ :=
  Finset.sum_nonneg fun _ _ => by
    split_ifs
    · exact h _
    · exact le_rfl

/-- The statement of the raising lemma for a set `P` of constrained positions: `a` and `a'` agree
except at the label `j`, where `a j ≤ a' j`. Then the weighted mean of `f` for `a` is at most
the one for `a'`. -/
def RaiseLemma {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [LinearOrder α] (P : Finset ι) (B : ι → Set α) (f : (ι → α) → ℝ) (a a' : κ → α) : Prop :=
  tot a (wt P B f) * tot a' (wt P B fun _ => 1) ≤ tot a' (wt P B f) * tot a (wt P B fun _ => 1)

section Step

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [LinearOrder α]
  {P : Finset ι} {B : ι → Set α} {f : (ι → α) → ℝ} {j : κ} {a a' : κ → α}

/-- A position `p` that does not separate `a j` from `a' j` contributes the same count and a
larger value. -/
lemma common_le (hf0 : ∀ x, 0 ≤ f x) (hf : MonoOff P f) (haa : ∀ i, i ≠ j → a i = a' i)
    (hj : a j ≤ a' j) (p : ι) (hp : p ∈ P → (a j ∈ B p ↔ a' j ∈ B p)) :
    totAt p j a (wt P B f) ≤ totAt p j a' (wt P B f) := by
  have hle : ∀ i, a i ≤ a' i := fun i => by
    by_cases h : i = j
    · subst h; exact hj
    · exact (haa i h).le
  unfold totAt
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs with hσ
  · have hiff : (∀ q ∈ P, (a ∘ σ) q ∈ B q) ↔ ∀ q ∈ P, (a' ∘ σ) q ∈ B q := by
      refine forall₂_congr fun q hq => ?_
      by_cases hqp : q = p
      · subst hqp
        simpa [hσ] using hp hq
      · have : σ q ≠ j := fun h => hqp (σ.injective (h.trans hσ.symm))
        simp [haa _ this]
    unfold wt
    split_ifs with h1 h2 h2
    · exact hf _ _ fun i _ => hle _
    · exact absurd (hiff.1 h1) h2
    · exact hf0 _
    · exact le_rfl
  · exact le_rfl

/-- For the counts the two contributions are equal. -/
lemma common_eq (haa : ∀ i, i ≠ j → a i = a' i) (p : ι)
    (hp : p ∈ P → (a j ∈ B p ↔ a' j ∈ B p)) :
    totAt p j a' (wt P B fun _ => 1) = totAt p j a (wt P B fun _ => 1) := by
  unfold totAt
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with hσ
  · have hiff : (∀ q ∈ P, (a ∘ σ) q ∈ B q) ↔ ∀ q ∈ P, (a' ∘ σ) q ∈ B q := by
      refine forall₂_congr fun q hq => ?_
      by_cases hqp : q = p
      · subst hqp
        simpa [hσ] using hp hq
      · have : σ q ≠ j := fun h => hqp (σ.injective (h.trans hσ.symm))
        simp [haa _ this]
    unfold wt
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.2 h1) h2
    · exact absurd (hiff.1 h2) h1
    · rfl
  · rfl

open Classical in
/-- Split by the label at a constrained position `p`. -/
lemma tot_eq_sum_cof {p : ι} (hp : p ∈ P) (g : (ι → α) → ℝ) (b : κ → α) :
    tot b (wt P B g) = ∑ i : κ, if b i ∈ B p then cof P B g p i b else 0 := by
  rw [tot_eq_sum_label p]
  exact Finset.sum_congr rfl fun i _ => totAt_wt B g hp i b

/-- The induction hypothesis: raising one value on the positions other than `p` and the labels
other than `j`. -/
def Smaller (P : Finset ι) (B : ι → Set α) (f : (ι → α) → ℝ) (j : κ) (d : α) : Prop :=
  ∀ p ∈ P, ∀ (i : {k : κ // k ≠ j}) (b b' : {k : κ // k ≠ j} → α), (∀ k, k ≠ i → b k = b' k) →
    b i ≤ b' i → RaiseLemma (rest P p) (fun q => B q.1) (fun x => f (ext p d x)) b b'

/-- *Entering*: if `p` accepts `a' j` but not `a j`, then in every arrangement of `a` it holds
something above `a j`. -/
lemma entering (hB : ∀ p ∈ P, (B p).OrdConnected) (hf : MonoOff P f)
    (haa : ∀ i, i ≠ j → a i = a' i) (hj : a j ≤ a' j) (ih : Smaller P B f j (a j))
    {p : ι} (hp : p ∈ P) (h' : a' j ∈ B p) (h : a j ∉ B p) :
    tot a (wt P B f) * totAt p j a' (wt P B fun _ => 1) ≤
      totAt p j a' (wt P B f) * tot a (wt P B fun _ => 1) := by
  classical
  have hs : (fun k : {k // k ≠ j} => a' (Equiv.swap j j k)) = fun k : {k // k ≠ j} => a k := by
    funext k
    simp [haa _ k.2]
  rw [totAt_wt B f hp, totAt_wt B _ hp, ite_eq_left h', ite_eq_left h', tot_eq_sum_cof hp,
    tot_eq_sum_cof hp, Finset.sum_mul, Finset.mul_sum,
    cof_eq_tot B hf hp (a j) j j a', cof_eq_tot B (MonoOff.one P) hp (a j) j j a', hs]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · have hij : i ≠ j := fun e => h (e ▸ hi)
    rw [cof_eq_tot B hf hp (a j) i j a, cof_eq_tot B (MonoOff.one P) hp (a j) i j a]
    refine ih p hp ⟨i, hij⟩ _ _ ?_ ?_
    · intro k hk
      have hki : k.1 ≠ i := fun e => hk (Subtype.ext e)
      simp [Equiv.swap_apply_of_ne_of_ne hki k.2]
    · have : a j ≤ a i := by
        by_contra hlt
        exact h ((hB p hp).out hi h' ⟨(not_le.1 hlt).le, hj⟩)
      simpa using this
  · simp

/-- *Leaving*: if `p` accepts `a j` but not `a' j`, then in every arrangement of `a'` it holds
something below `a' j`. -/
lemma leaving (hB : ∀ p ∈ P, (B p).OrdConnected) (hf : MonoOff P f)
    (haa : ∀ i, i ≠ j → a i = a' i) (hj : a j ≤ a' j) (ih : Smaller P B f j (a j))
    {p : ι} (hp : p ∈ P) (h : a j ∈ B p) (h' : a' j ∉ B p) :
    totAt p j a (wt P B f) * tot a' (wt P B fun _ => 1) ≤
      tot a' (wt P B f) * totAt p j a (wt P B fun _ => 1) := by
  classical
  have hs : (fun k : {k // k ≠ j} => a (Equiv.swap j j k)) = fun k : {k // k ≠ j} => a k := by
    funext k
    simp
  rw [totAt_wt B f hp, totAt_wt B _ hp, ite_eq_left h, ite_eq_left h, tot_eq_sum_cof hp,
    tot_eq_sum_cof hp, Finset.sum_mul, Finset.mul_sum,
    cof_eq_tot B hf hp (a j) j j a, cof_eq_tot B (MonoOff.one P) hp (a j) j j a, hs]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · have hij : i ≠ j := fun e => h' (e ▸ hi)
    rw [cof_eq_tot B hf hp (a j) i j a', cof_eq_tot B (MonoOff.one P) hp (a j) i j a']
    refine ih p hp ⟨i, hij⟩ _ _ ?_ ?_
    · intro k hk
      have hki : k.1 ≠ i := fun e => hk (Subtype.ext e)
      simp [Equiv.swap_apply_of_ne_of_ne hki k.2, haa _ k.2]
    · have : a' i ≤ a' j := by
        by_contra hlt
        exact h' ((hB p hp).out h hi ⟨hj, (not_le.1 hlt).le⟩)
      simpa [haa i hij] using this
  · simp

/-- The induction step. -/
lemma raise_step (hB : ∀ p ∈ P, (B p).OrdConnected) (hf0 : ∀ x, 0 ≤ f x) (hf : MonoOff P f)
    (haa : ∀ i, i ≠ j → a i = a' i) (hj : a j ≤ a' j) (ih : Smaller P B f j (a j)) :
    RaiseLemma P B f a a' := by
  classical
  -- positions left by the moving value, and positions entered by it
  let Dn : ι → Prop := fun p => p ∈ P ∧ a j ∈ B p ∧ a' j ∉ B p
  let Up : ι → Prop := fun p => p ∈ P ∧ a' j ∈ B p ∧ a j ∉ B p
  have split_a : ∀ g : (ι → α) → ℝ, tot a (wt P B g) =
      (∑ p, if Dn p ∨ Up p then 0 else totAt p j a (wt P B g)) +
        ∑ p, if Dn p then totAt p j a (wt P B g) else 0 := by
    intro g
    rw [tot_eq_sum_pos j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : Dn p
    · simp [h1]
    · by_cases h2 : Up p
      · simp only [h1, h2, or_true, ite_true, ite_false, add_zero]
        rw [totAt_wt B g h2.1, ite_eq_right h2.2.2]
      · simp [h1, h2]
  have split_a' : ∀ g : (ι → α) → ℝ, tot a' (wt P B g) =
      (∑ p, if Dn p ∨ Up p then 0 else totAt p j a' (wt P B g)) +
        ∑ p, if Up p then totAt p j a' (wt P B g) else 0 := by
    intro g
    rw [tot_eq_sum_pos j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : Up p
    · simp [h1]
    · by_cases h2 : Dn p
      · simp only [h1, h2, true_or, ite_true, ite_false, add_zero]
        rw [totAt_wt B g h2.1, ite_eq_right h2.2.2]
      · simp [h1, h2]
  have hcom : ∀ p, ¬ (Dn p ∨ Up p) → p ∈ P → (a j ∈ B p ↔ a' j ∈ B p) := by
    intro p h hp
    constructor
    · intro h1
      by_contra h2
      exact h (Or.inl ⟨hp, h1, h2⟩)
    · intro h1
      by_contra h2
      exact h (Or.inr ⟨hp, h1, h2⟩)
  have h10 : ∀ x : ι → α, (0 : ℝ) ≤ (fun _ => 1) x := fun _ => zero_le_one
  -- the common part: equal counts, larger values
  have hx : (∑ p, if Dn p ∨ Up p then 0 else totAt p j a (wt P B f)) ≤
      ∑ p, if Dn p ∨ Up p then 0 else totAt p j a' (wt P B f) := by
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with h
    · exact le_rfl
    · exact common_le hf0 hf haa hj p (hcom p h)
  have hBB : (∑ p, if Dn p ∨ Up p then 0 else totAt p j a' (wt P B fun _ => 1)) =
      ∑ p, if Dn p ∨ Up p then 0 else totAt p j a (wt P B fun _ => 1) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · exact common_eq haa p (hcom p h)
  have nn : ∀ (Q : ι → Prop) [DecidablePred Q] (b : κ → α) (g : (ι → α) → ℝ), (∀ x, 0 ≤ g x) →
      0 ≤ ∑ p, if Q p then totAt p j b (wt P B g) else 0 := by
    intro Q _ b g hg
    refine Finset.sum_nonneg fun p _ => ?_
    split_ifs
    · exact totAt_nonneg (wt_nonneg hg) _ _ _
    · exact le_rfl
  have nn' : ∀ (Q : ι → Prop) [DecidablePred Q] (b : κ → α) (g : (ι → α) → ℝ), (∀ x, 0 ≤ g x) →
      0 ≤ ∑ p, if Q p then 0 else totAt p j b (wt P B g) := by
    intro Q _ b g hg
    refine Finset.sum_nonneg fun p _ => ?_
    split_ifs
    · exact le_rfl
    · exact totAt_nonneg (wt_nonneg hg) _ _ _
  have h1 : tot a (wt P B f) * (∑ p, if Up p then totAt p j a' (wt P B fun _ => 1) else 0) ≤
      (∑ p, if Up p then totAt p j a' (wt P B f) else 0) * tot a (wt P B fun _ => 1) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with h
    · exact entering hB hf haa hj ih h.1 h.2.1 h.2.2
    · simp
  have h2 : (∑ p, if Dn p then totAt p j a (wt P B f) else 0) * tot a' (wt P B fun _ => 1) ≤
      tot a' (wt P B f) * ∑ p, if Dn p then totAt p j a (wt P B fun _ => 1) else 0 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with h
    · exact leaving hB hf haa hj ih h.1 h.2.1 h.2.2
    · simp
  unfold RaiseLemma
  rw [split_a f, split_a (fun _ => 1)] at *
  rw [split_a' f, split_a' (fun _ => 1), hBB] at *
  exact mixture_le (nn' _ _ _ h10) (nn _ _ _ h10) (nn _ _ _ h10) hx (nn' _ _ _ hf0) h1 h2

end Step

/-- **Raising one value.** The conditions are order-connected sets (intervals of any kind), `f`
is nonnegative and increasing in the free coordinates. If the value of the label `j` goes up,
the conditional mean of `f` goes up. -/
theorem raise {α : Type*} [LinearOrder α] (n : ℕ) : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : Finset ι), P.card = n → ∀ (B : ι → Set α),
    (∀ p ∈ P, (B p).OrdConnected) → ∀ (f : (ι → α) → ℝ), (∀ x, 0 ≤ f x) → MonoOff P f →
    ∀ (j : κ) (a a' : κ → α), (∀ i, i ≠ j → a i = a' i) → a j ≤ a' j →
    RaiseLemma P B f a a' := by
  induction n with
  | zero =>
    intro ι κ _ _ _ _ P hP B hB f hf0 hf j a a' haa hj
    refine raise_step hB hf0 hf haa hj fun p hp => ?_
    rw [Finset.card_eq_zero.1 hP] at hp
    exact absurd hp (Finset.notMem_empty p)
  | succ n ih =>
    intro ι κ _ _ _ _ P hP B hB f hf0 hf j a a' haa hj
    refine raise_step hB hf0 hf haa hj fun p hp i b b' hb hi => ?_
    refine ih (rest P p) (by have := card_rest hp; omega) _ (fun q hq => hB q.1 (mem_rest.1 hq)) _
      (fun x => hf0 _) (hf.ext hp _) i b b' hb hi

end Perm
