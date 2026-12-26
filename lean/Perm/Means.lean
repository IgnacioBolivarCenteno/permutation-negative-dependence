import Perm.Statement
import Perm.Shift
import Mathlib.Tactic.Positivity

/-!
# From weighted sums to events of permutations

`interval_sum` is the interval theorem for an arbitrary increasing function `ψ` of `X_L`, in
cross-multiplied form.
-/

namespace Perm

open Finset

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- The closed interval `[l, u]`, with ends that may be infinite. -/
def ends (l : WithBot α) (u : WithTop α) : Set α := {x | l ≤ (x : WithBot α) ∧ (x : WithTop α) ≤ u}

lemma ends_ordConnected (l : WithBot α) (u : WithTop α) : (ends l u).OrdConnected :=
  ⟨fun _ hx _ hy _ hz =>
    ⟨hx.1.trans (WithBot.coe_le_coe.2 hz.1), (WithTop.coe_le_coe.2 hz.2).trans hy.2⟩⟩

lemma ends_below {l l' : WithBot α} {u u' : WithTop α} (hl : l ≤ l') (hu : u ≤ u') :
    SetBelow (ends l u) (ends l' u') := fun _ hx _ hy hyx =>
  ⟨⟨hl.trans hy.1, (WithTop.coe_le_coe.2 hyx.le).trans hx.2⟩,
    ⟨hy.1.trans (WithBot.coe_le_coe.2 hyx.le), hx.2.trans hu⟩⟩

/-- The weighted sum of the core files is the sum of `ψ (X_L)` over the event. -/
lemma tot_eq_sum_event (a : Fin n → α) (P : Finset (Fin n)) (l : Fin n → WithBot α)
    (u : Fin n → WithTop α) (f : (Fin n → α) → ℝ) :
    tot a (wt P (fun p => ends (l p) (u p)) f) = ∑ σ ∈ intervalEvent a P l u, f (X a σ) := by
  unfold intervalEvent tot
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold wt
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/-- **The interval theorem for increasing functions**, cross-multiplied:
`(∑_{E'} ψ(X_L)) * #E ≤ (∑_E ψ(X_L)) * #E'`. -/
theorem interval_sum (a : Fin n → α) (P L : Finset (Fin n)) (hPL : Disjoint P L)
    (l l' : Fin n → WithBot α) (u u' : Fin n → WithTop α)
    (hl : ∀ p ∈ P, l p ≤ l' p) (hu : ∀ p ∈ P, u p ≤ u' p)
    (ψ : (L → α) → ℝ) (hψ : Monotone ψ) :
    (∑ σ ∈ intervalEvent a P l' u', ψ (XOn a L σ)) * (#(intervalEvent a P l u) : ℝ) ≤
      (∑ σ ∈ intervalEvent a P l u, ψ (XOn a L σ)) * (#(intervalEvent a P l' u') : ℝ) := by
  classical
  -- shift `ψ` by a constant so that it is nonnegative on the values that occur
  let C : ℝ := ∑ σ : Equiv.Perm (Fin n), |ψ (XOn a L σ)|
  have hC : ∀ σ, 0 ≤ ψ (XOn a L σ) + C := by
    intro σ
    have h1 : |ψ (XOn a L σ)| ≤ C :=
      Finset.single_le_sum (f := fun σ => |ψ (XOn a L σ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ σ)
    have h2 := neg_abs_le (ψ (XOn a L σ))
    linarith
  let f : (Fin n → α) → ℝ := fun x => max (ψ (fun i : L => x i) + C) 0
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_right _ _
  have hf : MonoOff P f := by
    intro x y h
    refine max_le_max (add_le_add_left (hψ fun i => h i ?_) C) le_rfl
    exact fun hi => Finset.disjoint_left.1 hPL hi i.2
  have hfX : ∀ σ, f (X a σ) = ψ (XOn a L σ) + C := fun σ => max_eq_left (hC σ)
  have key := shift (a := a) (P := P) (B := fun p => ends (l p) (u p))
    (B' := fun p => ends (l' p) (u' p)) (f := f) (fun p _ => ends_ordConnected _ _)
    (fun p _ => ends_ordConnected _ _) hf0 hf (fun p hp => ends_below (hl p hp) (hu p hp))
  rw [tot_eq_sum_event, tot_eq_sum_event, tot_eq_sum_event, tot_eq_sum_event] at key
  simp only [hfX, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at key
  nlinarith [key]

/-- The interval theorem as an inequality between conditional means. -/
theorem interval_condMean (a : Fin n → α) (P L : Finset (Fin n)) (hPL : Disjoint P L)
    (l l' : Fin n → WithBot α) (u u' : Fin n → WithTop α)
    (hl : ∀ p ∈ P, l p ≤ l' p) (hu : ∀ p ∈ P, u p ≤ u' p)
    (hE : (intervalEvent a P l u).Nonempty) (hE' : (intervalEvent a P l' u').Nonempty)
    (ψ : (L → α) → ℝ) (hψ : Monotone ψ) :
    condMean (intervalEvent a P l' u') (fun σ => ψ (XOn a L σ)) ≤
      condMean (intervalEvent a P l u) (fun σ => ψ (XOn a L σ)) := by
  have h1 : (0 : ℝ) < #(intervalEvent a P l u) := by exact_mod_cast hE.card_pos
  have h2 : (0 : ℝ) < #(intervalEvent a P l' u') := by exact_mod_cast hE'.card_pos
  unfold condMean
  rw [div_le_div_iff₀ h2 h1]
  exact interval_sum a P L hPL l l' u u' hl hu ψ hψ

/-- Lower ends that describe the three kinds of condition. -/
noncomputable def lowEnd (I K : Finset (Fin n)) (xI : I → α) (xK : K → α) (p : Fin n) :
    WithBot α :=
  (if h : p ∈ I then (xI ⟨p, h⟩ : WithBot α) else ⊥) ⊔
    if h : p ∈ K then (xK ⟨p, h⟩ : WithBot α) else ⊥

/-- Upper ends that describe the three kinds of condition. -/
noncomputable def highEnd (J K : Finset (Fin n)) (xJ : J → α) (xK : K → α) (p : Fin n) :
    WithTop α :=
  (if h : p ∈ J then (xJ ⟨p, h⟩ : WithTop α) else ⊤) ⊓
    if h : p ∈ K then (xK ⟨p, h⟩ : WithTop α) else ⊤

lemma threeEvent_eq (a : Fin n → α) (I J K : Finset (Fin n)) (xI : I → α) (xJ : J → α)
    (xK : K → α) : threeEvent a I J K xI xJ xK =
      intervalEvent a (I ∪ J ∪ K) (lowEnd I K xI xK) (highEnd J K xJ xK) := by
  ext σ
  simp only [threeEvent, intervalEvent, lowEnd, highEnd, Finset.mem_filter, Finset.mem_univ,
    true_and, sup_le_iff, le_inf_iff, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2, h3⟩ p _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · split_ifs with h
      · exact WithBot.coe_le_coe.2 (h1 ⟨p, h⟩)
      · exact bot_le
    · split_ifs with h
      · exact WithBot.coe_le_coe.2 (h3 ⟨p, h⟩).ge
      · exact bot_le
    · split_ifs with h
      · exact WithTop.coe_le_coe.2 (h2 ⟨p, h⟩)
      · exact le_top
    · split_ifs with h
      · exact WithTop.coe_le_coe.2 (h3 ⟨p, h⟩).le
      · exact le_top
  · intro h
    refine ⟨fun i => ?_, fun j => ?_, fun k => le_antisymm ?_ ?_⟩
    · have := (h i.1 (Or.inl (Or.inl i.2))).1.1
      rw [dite_eq_left i.2] at this
      exact WithBot.coe_le_coe.1 this
    · have := (h j.1 (Or.inl (Or.inr j.2))).2.1
      rw [dite_eq_left j.2] at this
      exact WithTop.coe_le_coe.1 this
    · have := (h k.1 (Or.inr k.2)).2.2
      rw [dite_eq_left k.2] at this
      exact WithTop.coe_le_coe.1 this
    · have := (h k.1 (Or.inr k.2)).1.2
      rw [dite_eq_left k.2] at this
      exact WithBot.coe_le_coe.1 this

lemma lowEnd_mono (I K : Finset (Fin n)) {xI xI' : I → α} {xK xK' : K → α} (hI : xI ≤ xI')
    (hK : xK ≤ xK') (p : Fin n) : lowEnd I K xI xK p ≤ lowEnd I K xI' xK' p := by
  refine sup_le_sup ?_ ?_
  · split_ifs
    · exact WithBot.coe_le_coe.2 (hI _)
    · exact le_rfl
  · split_ifs
    · exact WithBot.coe_le_coe.2 (hK _)
    · exact le_rfl

lemma highEnd_mono (J K : Finset (Fin n)) {xJ xJ' : J → α} {xK xK' : K → α} (hJ : xJ ≤ xJ')
    (hK : xK ≤ xK') (p : Fin n) : highEnd J K xJ xK p ≤ highEnd J K xJ' xK' p := by
  refine inf_le_inf ?_ ?_
  · split_ifs
    · exact WithTop.coe_le_coe.2 (hJ _)
    · exact le_rfl
  · split_ifs
    · exact WithTop.coe_le_coe.2 (hK _)
    · exact le_rfl

end Perm
