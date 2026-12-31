import QubitMeasurements.Five.Exclusion

/-!
# Excluding an isolated column

A proof of the isolated-axis bound in §5.1 of Amos J. Maley, *Extremal
Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates*.
Rescaling the isolated column lets us use the existing six-vector frame
estimate in place of a separate planar estimate.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

private lemma isolated_scalar {L Q l w : ℝ} (hQ : L ^ 2 ≤ 4 * Q)
    (hw : w = L / 2 ∨ (l = 0 ∧ w = 0))
    (h : 2 * (w + L) ^ 2 + 3 * (w ^ 2 + Q) ≤ 9 * (1 - l ^ 2 + w ^ 2)) :
    (l + L) ^ 2 ≤ 17 / 5 := by
  rcases hw with rfl | ⟨rfl, rfl⟩
  · have hp : 5 * L ^ 2 ≤ 12 * (1 - l ^ 2) := by linarith
    linarith only [hp, sq_nonneg (5 * L - 12 * l)]
  · linarith

variable (hsix : ∀ {x : Fin 6 → EuclideanSpace ℝ (Fin 3)} {b : ℝ},
  (∀ ε : Fin 6 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ b) →
    2 * (∑ i, ‖x i‖) ^ 2 + 3 * ∑ i, ‖x i‖ ^ 2 ≤ 9 * b ^ 2)

include hsix

set_option maxHeartbeats 800000 in
/-- An isolated column forces the squared length sum below the strict comparison.
The hypothesis `hsix` is the statement of `SixVec.six_structural`. -/
lemma isolated_bound {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hx : maxSignedSum x ≤ 1)
    (i : Fin 5) (hi : ∀ j, j ≠ i → ⟪x i, x j⟫ = 0) : normSum x ^ 2 ≤ 17 / 5 := by
  let y := fun j : Fin 4 => x (i.succAbove j)
  let L := ∑ j, ‖y j‖
  let Q := ∑ j, ‖y j‖ ^ 2
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hQ : L ^ 2 ≤ 4 * Q := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1 : ℝ))
      (fun j => ‖y j‖)
    simpa [L, Q] using h
  -- The extra column has length L/2 unless the original column was zero.
  let w := (L / 2 / ‖x i‖) • x i
  have hw : ‖w‖ = L / 2 ∨ (‖x i‖ = 0 ∧ ‖w‖ = 0) := by
    by_cases h : x i = 0
    · right
      simp [w, h]
    · left
      have hp : 0 < ‖x i‖ := norm_pos_iff.mpr h
      unfold w
      have hdiv := div_nonneg (div_nonneg hL (by norm_num : (0 : ℝ) ≤ 2)) hp.le
      rw [norm_smul, Real.norm_of_nonneg hdiv, div_mul_cancel₀ _ hp.ne']
  have ho (ε : Fin 4 → ℤˣ) : ⟪x i, ∑ j, ε j • y j⟫ = 0 := by
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
      show ⟪x i, y j⟫ = 0 from hi _ (i.succAbove_ne j), mul_zero]
  have hy (ε : Fin 4 → ℤˣ) : ‖∑ j, ε j • y j‖ ^ 2 ≤ 1 - ‖x i‖ ^ 2 := by
    have h := maxSignedSum_le_iff.mp hx (i.insertNth 1 ε)
    rw [Fin.sum_univ_succAbove _ i] at h
    have h' : ‖x i + ∑ j, ε j • y j‖ ≤ 1 := by simpa [y] using h
    have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h'
    rw [norm_add_sq_real, ho ε, mul_zero, add_zero] at hsq
    linarith only [hsq]
  let z : Fin 6 → EuclideanSpace ℝ (Fin 3) := Fin.cons 0 (Fin.cons w y)
  have hz (ε : Fin 6 → ℤˣ) :
      ‖∑ j, ε j • z j‖ ≤ √(1 - ‖x i‖ ^ 2 + ‖w‖ ^ 2) := by
    let η := fun j : Fin 4 => ε j.succ.succ
    have hw' : ⟪ε (0 : Fin 5).succ • w, ∑ j, η j • y j⟫ = 0 := by
      unfold w
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
        real_inner_smul_left, ho, mul_zero, mul_zero]
    apply Real.le_sqrt_of_sq_le
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [z, Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add]
    change ‖ε (0 : Fin 5).succ • w + ∑ j, η j • y j‖ ^ 2 ≤ _
    rw [norm_add_sq_real, hw', mul_zero, add_zero, norm_units_zsmul]
    linarith only [hy η]
  have hc : 0 ≤ 1 - ‖x i‖ ^ 2 + ‖w‖ ^ 2 := by
    linarith only [hy 1, sq_nonneg ‖∑ j, (1 : Fin 4 → ℤˣ) j • y j‖, sq_nonneg ‖w‖]
  have h := hsix hz
  have hs : (∑ j, ‖z j‖) = ‖w‖ + L := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [z, L]
  have hq : (∑ j, ‖z j‖ ^ 2) = ‖w‖ ^ 2 + Q := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [z, Q]
  rw [hs, hq, Real.sq_sqrt hc] at h
  unfold normSum
  rw [Fin.sum_univ_succAbove _ i]
  exact isolated_scalar hQ hw h

/-- Every column of a maximizing quintuple has a nonorthogonal partner. -/
lemma not_isolated_of_optimal {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hx : maxSignedSum x ≤ 1) (hmax : normSum x = R 5) (i : Fin 5) :
    ∃ j, j ≠ i ∧ ⟪x i, x j⟫ ≠ 0 := by
  by_contra! hi
  have h := isolated_bound hsix hx i hi
  rw [hmax] at h
  exact strict_comparison.not_ge h

end QubitSettings.Five
