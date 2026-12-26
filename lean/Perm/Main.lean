import Perm.Means

/-!
# Main theorems
-/

namespace Perm

open Finset

open Classical in
/-- **Interval theorem, with counts.** See `IntervalStatement` for the explanation: for closed
intervals moved up at every position of `P`, the law of `X_L` given the lower intervals dominates
the law given the higher ones, on every up-set `U`. -/
theorem interval_theorem {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α)
    (P L : Finset (Fin n)) (hPL : Disjoint P L)
    (l l' : Fin n → WithBot α) (u u' : Fin n → WithTop α)
    (hl : ∀ p ∈ P, l p ≤ l' p) (hu : ∀ p ∈ P, u p ≤ u' p)
    (U : Set (L → α)) (hU : IsUpperSet U) :
    #{σ ∈ intervalEvent a P l' u' | XOn a L σ ∈ U} * #(intervalEvent a P l u) ≤
      #{σ ∈ intervalEvent a P l u | XOn a L σ ∈ U} * #(intervalEvent a P l' u') := by
  have hψ : Monotone fun x : L → α => if x ∈ U then (1 : ℝ) else 0 := by
    intro x y hxy
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hU hxy h1) h2
    · exact zero_le_one
    · exact le_rfl
  have h := interval_sum a P L hPL l l' u u' hl hu _ hψ
  simp only [Finset.sum_boole] at h
  exact_mod_cast h

/-- **Conjecture 3.4** of Su, Zou, Hu, "Negative dependence in knockout tournaments". See
`Conjecture34` for the explanation. -/
theorem conjecture_3_4 {n : ℕ} (a : Fin n → ℝ) (I J K L : Finset (Fin n))
    (_ : Disjoint I J) (_ : Disjoint I K) (_ : Disjoint J K)
    (hIL : Disjoint I L) (hJL : Disjoint J L) (hKL : Disjoint K L)
    (ψ : (L → ℝ) → ℝ) (hψ : Monotone ψ) :
    AntitoneOn
      (fun x : (I → ℝ) × (J → ℝ) × (K → ℝ) =>
        condMean (threeEvent a I J K x.1 x.2.1 x.2.2) (fun σ => ψ (XOn a L σ)))
      {x | (threeEvent a I J K x.1 x.2.1 x.2.2).Nonempty} := by
  rintro ⟨xI, xJ, xK⟩ hx ⟨xI', xJ', xK'⟩ hx' ⟨hI, hJ, hK⟩
  simp only [Set.mem_ofPred_eq, threeEvent_eq] at hx hx' ⊢
  exact interval_condMean a (I ∪ J ∪ K) L
    (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIL, hJL⟩, hKL⟩) _ _ _ _
    (fun p _ => lowEnd_mono I K hI hK p) (fun p _ => highEnd_mono J K hJ hK p) hx hx' ψ hψ

/-- `IntervalStatement` holds. -/
theorem intervalStatement_holds : IntervalStatement :=
  fun _ _ _ a P L hPL l l' u u' hl hu U hU => interval_theorem a P L hPL l l' u u' hl hu U hU

/-- `Conjecture34` holds. -/
theorem conjecture34_holds : Conjecture34 :=
  fun _ a I J K L h1 h2 h3 h4 h5 h6 ψ hψ => conjecture_3_4 a I J K L h1 h2 h3 h4 h5 h6 ψ hψ

end Perm
