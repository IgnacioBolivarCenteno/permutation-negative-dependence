import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two inequalities on real numbers behind the induction and the final mixture -/

namespace Perm

/-- Lemma 2.1 of the paper. With `b = B / (B + M)` and similar weights this says: if the mean of
`x/B, Y/M` is at most `Z/K`, `Y/M` is at most the mean of `x'/B, Z/K`, and `x ≤ x'`, then the first
mean is at most the second one. -/
lemma mixture_le {x x' Y Z B M K : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hK : 0 ≤ K) (hx : x ≤ x')
    (hx0 : 0 ≤ x') (h1 : (x + Y) * K ≤ Z * (B + M)) (h2 : Y * (B + K) ≤ (x' + Z) * M) :
    (x + Y) * (B + K) ≤ (x' + Z) * (B + M) := by
  by_contra hc
  push Not at hc
  have hYB : x' * M < Y * B := by nlinarith [mul_le_mul_of_nonneg_right hx hB]
  have hZB : Z * B < x * K := by nlinarith [mul_le_mul_of_nonneg_right hx hB]
  have hBpos : 0 < B := by
    rcases hB.lt_or_eq with h | h
    · exact h
    · subst h
      nlinarith [mul_nonneg hx0 hM]
  have hBM : 0 < B + M := by linarith
  have h3 : (x + Y) * K * B < x * K * (B + M) :=
    calc (x + Y) * K * B ≤ Z * (B + M) * B := mul_le_mul_of_nonneg_right h1 hB
      _ = Z * B * (B + M) := by ring
      _ < x * K * (B + M) := mul_lt_mul_of_pos_right hZB hBM
  have h4 : K * (Y * B) < K * (x * M) := by nlinarith
  have h5 : Y * B < x * M := lt_of_mul_lt_mul_left h4 hK
  have h6 : x * M ≤ x' * M := mul_le_mul_of_nonneg_right hx hM
  linarith

/-- Comparison of two mixtures with a common part `F₀ / N₀`. -/
lemma common_part_le {F₀ F₁ F₂ N₀ N₁ N₂ : ℝ} (h21 : F₂ * N₁ ≤ F₁ * N₂) (h20 : F₂ * N₀ ≤ F₀ * N₂)
    (h01 : F₀ * N₁ ≤ F₁ * N₀) : (F₂ + F₀) * (N₁ + N₀) ≤ (F₁ + F₀) * (N₂ + N₀) := by
  nlinarith

/-- Transitivity of `F / N ≤ F' / N'` in cross-multiplied form. -/
lemma cross_trans {F₀ F₁ F₂ N₀ N₁ N₂ : ℝ} (h0 : 0 ≤ N₀) (h1 : 0 < N₁) (h2 : 0 ≤ N₂)
    (h01 : F₀ * N₁ ≤ F₁ * N₀) (h12 : F₁ * N₂ ≤ F₂ * N₁) : F₀ * N₂ ≤ F₂ * N₀ := by
  have : N₁ * (F₀ * N₂) ≤ N₁ * (F₂ * N₀) := by
    nlinarith [mul_le_mul_of_nonneg_right h01 h2, mul_le_mul_of_nonneg_right h12 h0]
  exact le_of_mul_le_mul_left this h1

end Perm
