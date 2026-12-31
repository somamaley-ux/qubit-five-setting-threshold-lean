import QubitMeasurements.Basic

/-!
# Pair bounds for the five-setting problem

The sharp bounds after the geometric reduction in Section 5.3 of Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates*.
Both losses have the same factorization.
-/

namespace QubitSettings.Five

private lemma pair_gap {A B K x y S : ℝ} (hB : 0 < B) (hAB : A < B) (hK : 0 < K)
    (h : K ^ 2 = B ^ 2 + (x - y) ^ 2)
    (hgap : 2 * K * (K - A) - S = (K - A) * (K - B)) :
    S ≤ 2 * K * (K - A) ∧ (S = 2 * K * (K - A) ↔ x = y) := by
  have hBK : B ≤ K := (sq_le_sq₀ hB.le hK.le).mp (by
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _))
  have hA : 0 < K - A := sub_pos.mpr (hAB.trans_le hBK)
  constructor
  · rw [← sub_nonneg, hgap]
    exact mul_nonneg hA.le (sub_nonneg.mpr hBK)
  · rw [eq_comm, ← sub_eq_zero, hgap, mul_eq_zero, or_iff_right hA.ne', sub_eq_zero,
        ← sq_eq_sq₀ hK.le hB.le, h, add_eq_left, sq_eq_zero_iff, sub_eq_zero]

/-- The first pair attains its bound exactly when the two transverse components
have the same magnitude in the oriented frame. -/
lemma first_pair {a b₁ b₂ m K l₁ l₂ : ℝ} (ha : 0 < a) (hm : 0 < m) (hK : 0 < K)
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hb : b₁ * b₂ = a * (a + m))
    (hl₁ : l₁ ^ 2 = a ^ 2 + b₁ ^ 2) (hl₂ : l₂ ^ 2 = a ^ 2 + b₂ ^ 2)
    (hcap : K ^ 2 = (m + 2 * a) ^ 2 + (b₁ - b₂) ^ 2) :
    (l₁ + l₂) ^ 2 ≤ 2 * K * (K - m) ∧ ((l₁ + l₂) ^ 2 = 2 * K * (K - m) ↔ b₁ = b₂) := by
  have hp : l₁ * l₂ = a * K := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, hl₁, hl₂, hcap]
    linear_combination (b₁ * b₂ + a * (m + 3 * a)) * hb
  apply pair_gap (by positivity) (by linarith) hK hcap
  linear_combination hcap - hl₁ - hl₂ - 2 * hp - 2 * hb

/-- The second pair attains its bound exactly when its projections on the
common axis coincide. -/
lemma second_pair {c₁ c₂ d e m r l₃ l₄ : ℝ} (hd : 0 < d) (he : 0 < e) (hr : 0 < r)
    (h₃ : 0 ≤ l₃) (h₄ : 0 ≤ l₄) (hc : c₁ * c₂ = d * (d + e))
    (hl₃ : l₃ ^ 2 = c₁ ^ 2 + d ^ 2) (hl₄ : l₄ ^ 2 = c₂ ^ 2 + d ^ 2)
    (hm : m = c₁ + c₂) (hrm : r ^ 2 = m ^ 2 + e ^ 2) :
    (l₃ + l₄) ^ 2 ≤ 2 * r * (r - e) ∧ ((l₃ + l₄) ^ 2 = 2 * r * (r - e) ↔ c₁ = c₂) := by
  subst m
  have hp : l₃ * l₄ = d * r := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, hl₃, hl₄, hrm]
    linear_combination (c₁ * c₂ + d * (e - d)) * hc
  have h : r ^ 2 = (e + 2 * d) ^ 2 + (c₁ - c₂) ^ 2 := by
    linear_combination hrm + 4 * hc
  apply pair_gap (by positivity) (by linarith) hr h
  linear_combination hrm - hl₃ - hl₄ - 2 * hp + 2 * hc

end QubitSettings.Five
