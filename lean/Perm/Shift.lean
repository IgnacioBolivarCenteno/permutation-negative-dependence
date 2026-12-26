import Perm.Raise

/-!
# Moving the allowed sets up (Section 3 of the paper, in terms of weighted sums)

First one position at a time, then all positions along a path whose events are all possible.
-/

namespace Perm

set_option linter.unusedSectionVars false

open Finset

/-- `C` lies below `C'` (the strong set order): whenever `x ∈ C`, `y ∈ C'` and `y < x`, both
points belong to both sets. For closed intervals `[l, u]`, `[l', u']` this holds as soon as
`l ≤ l'` and `u ≤ u'`. -/
def SetBelow {α : Type*} [LinearOrder α] (C C' : Set α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C', y < x → y ∈ C ∧ x ∈ C'

variable {ι κ : Type} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [LinearOrder α] {P : Finset ι} {B B' : ι → Set α} {f : (ι → α) → ℝ} {a : κ → α}

lemma wt_congr {S : Finset ι} (h : ∀ q ∈ S, B q = B' q) (g : (ι → α) → ℝ) :
    wt S B g = wt S B' g := by
  funext x
  have : (∀ q ∈ S, x q ∈ B q) ↔ ∀ q ∈ S, x q ∈ B' q :=
    forall₂_congr fun q hq => by rw [h q hq]
  unfold wt
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.1 h1) h2
  · exact absurd (this.2 h2) h1
  · rfl

/-- The law given that `p` holds label `i` goes down when the value `a i` goes up. -/
lemma cof_anti (hB : ∀ q ∈ P, (B q).OrdConnected) (hf0 : ∀ x, 0 ≤ f x) (hf : MonoOff P f)
    {p : ι} (hp : p ∈ P) {i i' : κ} (h : a i ≤ a i') :
    cof P B f p i' a * cof P B (fun _ => 1) p i a ≤
      cof P B f p i a * cof P B (fun _ => 1) p i' a := by
  by_cases hii : i = i'
  · subst hii
    exact le_rfl
  · rw [cof_eq_tot B hf hp (a i) i' i' a, cof_eq_tot B (MonoOff.one P) hp (a i) i' i' a,
      cof_eq_tot B hf hp (a i) i i' a, cof_eq_tot B (MonoOff.one P) hp (a i) i i' a]
    refine raise _ (rest P p) rfl _ (fun q hq => hB q.1 (mem_rest.1 hq)) _ (fun x => hf0 _)
      (hf.ext hp _) ⟨i, hii⟩ _ _ ?_ ?_
    · intro k hk
      have hki : k.1 ≠ i := fun e => hk (Subtype.ext e)
      simp [Equiv.swap_apply_of_ne_of_ne hki k.2]
    · simpa using h

/-- Two sets of labels at position `p`, the first with lower values than the second. -/
lemma cof_sum_anti (hB : ∀ q ∈ P, (B q).OrdConnected) (hf0 : ∀ x, 0 ≤ f x) (hf : MonoOff P f)
    {p : ι} (hp : p ∈ P) (Q R : κ → Prop) [DecidablePred Q] [DecidablePred R]
    (h : ∀ i i', Q i → R i' → a i ≤ a i') :
    (∑ i', if R i' then cof P B f p i' a else 0) *
        (∑ i, if Q i then cof P B (fun _ => 1) p i a else 0) ≤
      (∑ i, if Q i then cof P B f p i a else 0) *
        ∑ i', if R i' then cof P B (fun _ => 1) p i' a else 0 := by
  rw [mul_comm (∑ i, if Q i then cof P B f p i a else 0), Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · rw [mul_comm (cof P B (fun _ => 1) p i' a)]
    exact cof_anti hB hf0 hf hp (h i i' h2 h1)
  all_goals simp

/-- Moving the allowed set at one position `p` up. -/
lemma shift_one (hB : ∀ q ∈ P, (B q).OrdConnected) (hf0 : ∀ x, 0 ≤ f x) (hf : MonoOff P f)
    {p : ι} (hp : p ∈ P) (hso : SetBelow (B p) (B' p)) (hq : ∀ q ∈ P, q ≠ p → B q = B' q) :
    tot a (wt P B' f) * tot a (wt P B fun _ => 1) ≤
      tot a (wt P B f) * tot a (wt P B' fun _ => 1) := by
  classical
  have hcof : ∀ g i, cof P B' g p i a = cof P B g p i a := by
    intro g i
    unfold cof
    rw [wt_congr (S := P.erase p) (B := B') (B' := B)]
    intro q hq'
    exact (hq q (Finset.mem_of_mem_erase hq') (Finset.ne_of_mem_erase hq')).symm
  have e : ∀ g, tot a (wt P B g) =
      (∑ i, if a i ∈ B p ∧ a i ∉ B' p then cof P B g p i a else 0) +
        ∑ i, if a i ∈ B p ∧ a i ∈ B' p then cof P B g p i a else 0 := by
    intro g
    rw [tot_eq_sum_cof hp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : a i ∈ B p <;> by_cases h2 : a i ∈ B' p <;> simp [h1, h2]
  have e' : ∀ g, tot a (wt P B' g) =
      (∑ i, if a i ∈ B' p ∧ a i ∉ B p then cof P B g p i a else 0) +
        ∑ i, if a i ∈ B p ∧ a i ∈ B' p then cof P B g p i a else 0 := by
    intro g
    rw [tot_eq_sum_cof hp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcof]
    by_cases h1 : a i ∈ B p <;> by_cases h2 : a i ∈ B' p <;> simp [h1, h2]
  rw [e, e, e', e']
  refine common_part_le ?_ ?_ ?_
  · refine cof_sum_anti hB hf0 hf hp _ _ fun i i' h h' => ?_
    by_contra hlt
    exact h.2 (hso _ h.1 _ h'.1 (not_le.1 hlt)).2
  · refine cof_sum_anti hB hf0 hf hp _ _ fun i i' h h' => ?_
    by_contra hlt
    exact h'.2 (hso _ h.1 _ h'.1 (not_le.1 hlt)).1
  · refine cof_sum_anti hB hf0 hf hp _ _ fun i i' h h' => ?_
    by_contra hlt
    exact h.2 (hso _ h.1 _ h'.2 (not_le.1 hlt)).2

/-- Larger allowed sets give a larger count. -/
lemma tot_one_mono (h : ∀ q ∈ P, B q ⊆ B' q) :
    tot a (wt P B fun _ => 1) ≤ tot a (wt P B' fun _ => 1) := by
  refine Finset.sum_le_sum fun σ _ => ?_
  unfold wt
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun q hq => h q hq (h1 q hq)) h2
  · exact zero_le_one
  · exact le_rfl

/-- Moving the allowed sets up at all positions of `P`, if the mixed events are possible. -/
lemma shift_chain (hB : ∀ q ∈ P, (B q).OrdConnected) (hB' : ∀ q ∈ P, (B' q).OrdConnected)
    (hf0 : ∀ x, 0 ≤ f x) (hf : MonoOff P f) (hso : ∀ q ∈ P, SetBelow (B q) (B' q))
    (hpos : ∀ Q : Finset ι, 0 < tot a (wt P (fun q => if q ∈ Q then B' q else B q) fun _ => 1)) :
    tot a (wt P B' f) * tot a (wt P B fun _ => 1) ≤
      tot a (wt P B f) * tot a (wt P B' fun _ => 1) := by
  have key : ∀ Q : Finset ι, Q ⊆ P →
      tot a (wt P (fun q => if q ∈ Q then B' q else B q) f) * tot a (wt P B fun _ => 1) ≤
        tot a (wt P B f) * tot a (wt P (fun q => if q ∈ Q then B' q else B q) fun _ => 1) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => intro _; simp
    | insert p Q hpQ ih =>
      intro hQ
      have hp : p ∈ P := hQ (Finset.mem_insert_self p Q)
      have h1 := ih fun q hq => hQ (Finset.mem_insert_of_mem hq)
      have h2 := shift_one (a := a) (B := fun q => if q ∈ Q then B' q else B q)
        (B' := fun q => if q ∈ insert p Q then B' q else B q) (f := f)
        (fun q hq => by
          split_ifs
          · exact hB' q hq
          · exact hB q hq) hf0 hf hp
        (by simpa [hpQ] using hso p hp)
        (fun q _ hqp => by simp [Finset.mem_insert, hqp])
      exact cross_trans (tot_nonneg (wt_nonneg fun _ => zero_le_one) _) (hpos Q)
        (tot_nonneg (wt_nonneg fun _ => zero_le_one) _) h2 h1
  have h := key P (Finset.Subset.refl P)
  rwa [wt_congr (B := fun q => if q ∈ P then B' q else B q) (B' := B') (by simp +contextual) f,
    wt_congr (B := fun q => if q ∈ P then B' q else B q) (B' := B') (by simp +contextual)] at h

lemma exists_of_tot_pos (h : 0 < tot a (wt P B fun _ => 1)) :
    ∃ σ : ι ≃ κ, ∀ q ∈ P, a (σ q) ∈ B q := by
  by_contra hc
  push Not at hc
  refine h.ne' (Finset.sum_eq_zero fun σ _ => ?_)
  obtain ⟨q, hq, hn⟩ := hc σ
  unfold wt
  rw [ite_eq_right]
  exact fun h' => hn (h' q hq)

lemma tot_eq_zero (h : tot a (wt P B fun _ => 1) = 0) (g : (ι → α) → ℝ) :
    tot a (wt P B g) = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    fun (σ : ι ≃ κ) _ => wt_nonneg (B := B) (P := P) (f := fun _ => (1 : ℝ))
      (fun _ => zero_le_one) (a ∘ σ)).1 h σ (Finset.mem_univ σ)
  unfold wt at h0 ⊢
  split_ifs at h0 ⊢ with h1
  · exact absurd h0 one_ne_zero
  · rfl

/-- **The theorem in terms of weighted sums**, for order-connected sets `B q` below `B' q`.
The path goes from `B` to the set `M` between them, and then to `B'`. -/
theorem shift (hB : ∀ q ∈ P, (B q).OrdConnected) (hB' : ∀ q ∈ P, (B' q).OrdConnected)
    (hf0 : ∀ x, 0 ≤ f x) (hf : MonoOff P f) (hso : ∀ q ∈ P, SetBelow (B q) (B' q)) :
    tot a (wt P B' f) * tot a (wt P B fun _ => 1) ≤
      tot a (wt P B f) * tot a (wt P B' fun _ => 1) := by
  have n1 : ∀ (D : ι → Set α), 0 ≤ tot a (wt P D fun _ => 1) := fun D =>
    tot_nonneg (wt_nonneg fun _ => zero_le_one) _
  rcases (n1 B).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact mul_nonneg (tot_nonneg (wt_nonneg hf0) _) (n1 B')
  rcases (n1 B').eq_or_lt with h0 | hpos'
  · rw [tot_eq_zero h0.symm f, ← h0, zero_mul, mul_zero]
  obtain ⟨σ, hσ⟩ := exists_of_tot_pos hpos
  obtain ⟨σ', hσ'⟩ := exists_of_tot_pos hpos'
  let M : ι → Set α := fun q => {x | (∃ b ∈ B q, b ≤ x) ∧ ∃ b ∈ B' q, x ≤ b}
  have hM : ∀ q ∈ P, (M q).OrdConnected := fun q _ => ⟨by
    rintro x ⟨⟨b, hb, hbx⟩, _⟩ y ⟨_, ⟨c, hc, hyc⟩⟩ z ⟨hxz, hzy⟩
    exact ⟨⟨b, hb, hbx.trans hxz⟩, ⟨c, hc, hzy.trans hyc⟩⟩⟩
  have hBM : ∀ q ∈ P, B q ⊆ M q := by
    intro q hq x hx
    refine ⟨⟨x, hx, le_rfl⟩, ?_⟩
    rcases le_or_gt x (a (σ' q)) with h | h
    · exact ⟨_, hσ' q hq, h⟩
    · exact ⟨x, (hso q hq x hx _ (hσ' q hq) h).2, le_rfl⟩
  have hBM' : ∀ q ∈ P, B' q ⊆ M q := by
    intro q hq x hx
    refine ⟨?_, ⟨x, hx, le_rfl⟩⟩
    rcases le_or_gt (a (σ q)) x with h | h
    · exact ⟨_, hσ q hq, h⟩
    · exact ⟨x, (hso q hq _ (hσ q hq) x hx h).1, le_rfl⟩
  have s1 : tot a (wt P M f) * tot a (wt P B fun _ => 1) ≤
      tot a (wt P B f) * tot a (wt P M fun _ => 1) := by
    refine shift_chain hB hM hf0 hf ?_ ?_
    · rintro q hq x hx y ⟨⟨b, hb, hby⟩, _⟩ hyx
      exact ⟨(hB q hq).out hb hx ⟨hby, hyx.le⟩, hBM q hq hx⟩
    · intro Q
      refine hpos.trans_le (tot_one_mono fun q hq => ?_)
      split_ifs
      · exact hBM q hq
      · exact subset_rfl
  have s2 : tot a (wt P B' f) * tot a (wt P M fun _ => 1) ≤
      tot a (wt P M f) * tot a (wt P B' fun _ => 1) := by
    refine shift_chain hM hB' hf0 hf ?_ ?_
    · rintro q hq x ⟨_, ⟨b, hb, hxb⟩⟩ y hy hyx
      exact ⟨hBM' q hq hy, (hB' q hq).out hy hb ⟨hyx.le, hxb⟩⟩
    · intro Q
      refine hpos'.trans_le (tot_one_mono fun q hq => ?_)
      split_ifs
      · exact subset_rfl
      · exact hBM' q hq
  exact cross_trans (n1 B') (hpos.trans_le (tot_one_mono hBM)) (n1 B) s2 s1

end Perm
