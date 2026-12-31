import QubitMeasurements.Five.Reduction

/-!
# The normalized five-setting parameters

At equality, the three ratios in §5.4 of Amos J. Maley, *Extremal Binary Qubit
Measurements: Rigidity, Thresholds, and Cut Certificates*, determine the
symmetric realization. The signed cap fixes its remaining scale.
-/

namespace QubitSettings.Five.Orbit

/-- Recover the parameters of any interior maximizer in the unit-cap normalization. -/
theorem optimal_parameters {K m r E : ℝ} (hm : 0 < m) (hmK : m < K)
    (he : 0 < E) (hr : 0 < r) (hrm : r ^ 2 = m ^ 2 + E ^ 2)
    (hcap : K ^ 2 + E ^ 2 = 1)
    (hmax : R 5 ≤ objective (m ^ 2) (E ^ 2) (K ^ 2 - m ^ 2)) :
    K = 2 * t * r ∧ m = 2 * c * r ∧ E = e * r ∧ r = (√(4 * t ^ 2 + e ^ 2))⁻¹ := by
  have hk := hm.trans hmK
  have hw : 0 < K ^ 2 - m ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hm.le hk.le).mpr hmK)
  have hsum : m ^ 2 + E ^ 2 + (K ^ 2 - m ^ 2) = 1 := by linarith only [hcap]
  obtain ⟨h₁, h₂, h₃, _, _, _⟩ :=
    objective_parameters_of_max (sq_pos_of_pos hm) (sq_pos_of_pos he) hw hsum
      (fun _ _ _ ha hb hc hs => (objective_le_R ha hb hc hs).trans hmax)
  rw [Real.sqrt_sq he.le, ← hrm, Real.sqrt_sq hr.le] at h₁
  rw [Real.sqrt_sq hm.le, sub_add_cancel, Real.sqrt_sq hk.le] at h₂
  rw [Real.sqrt_sq hm.le, ← hrm, Real.sqrt_sq hr.le] at h₃
  have hE : E = e * r := h₁.trans (mul_comm _ _)
  have hM : m = 2 * c * r := by
    unfold c u
    simpa only [mul_assoc] using h₃
  have hK : K = 2 * t * r := by
    change m = K * (1 - 2 * v ^ 2) at h₂
    apply mul_right_cancel₀ denom_pos.ne'
    rw [← h₂, hM, ← t_mul]
    ring
  refine ⟨hK, hM, hE, ?_⟩
  rw [← one_div]
  apply (eq_div_iff cap_pos.ne').mpr
  apply (sq_eq_sq₀ (mul_nonneg hr.le cap_pos.le) zero_le_one).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
  rw [hK, hE] at hcap
  linarith only [hcap]

end QubitSettings.Five.Orbit
