import QubitMeasurements.Five.Exclusion

/-!
# Full rank at five settings

For the rank step of §3 of Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*, the known six-setting value
suffices. Append a zero column for an upper bound or a perpendicular unit
column to rule out rank loss.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

private lemma extend_perpendicular {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hx : maxSignedSum x ≤ 1) (w : EuclideanSpace ℝ (Fin 3))
    (hw : ∀ j, ⟪w, x j⟫ = 0) :
    (‖w‖ + normSum x) ^ 2 ≤ R 6 ^ 2 * (1 + ‖w‖ ^ 2) := by
  let y : Fin 6 → EuclideanSpace ℝ (Fin 3) := Fin.cons w x
  let M := √(1 + ‖w‖ ^ 2)
  have hM : 0 < M := by unfold M; positivity
  have hy (ε : Fin 6 → ℤˣ) : ‖∑ j, ε j • y j‖ ≤ M := by
    let η := fun j : Fin 5 => ε j.succ
    have ho : ⟪ε 0 • w, ∑ j, η j • x j⟫ = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro j _
      simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
        real_inner_smul_right, hw, mul_zero]
    have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (maxSignedSum_le_iff.mp hx η)
    rw [Fin.sum_univ_succ]
    simp only [y, Fin.cons_zero, Fin.cons_succ]
    apply Real.le_sqrt_of_sq_le
    rw [norm_add_sq_real, ho, mul_zero, add_zero, norm_units_zsmul]
    linarith only [hsq]
  have h : normSum y / M ≤ R 6 := by
    refine (isGreatest_R 6).2 ⟨fun j => M⁻¹ • y j, maxSignedSum_le_iff.mpr ?_, ?_⟩
    · intro ε
      have he : ‖∑ j, ε j • M⁻¹ • y j‖ = ‖∑ j, ε j • y j‖ / M := by
        simp only [Units.smul_def, smul_comm (_ : ℤ) (M⁻¹), ← Finset.smul_sum,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM), div_eq_inv_mul]
      rw [he, div_le_iff₀ hM, one_mul]
      exact hy ε
    · simp only [normSum, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),
        ← Finset.mul_sum, div_eq_inv_mul]
  have hl : normSum y = ‖w‖ + normSum x := by
    unfold normSum
    rw [Fin.sum_univ_succ]
    simp [y]
  have hnonneg : 0 ≤ normSum y := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb := (div_le_iff₀ hM).mp h
  have hsq := (sq_le_sq₀ hnonneg (hnonneg.trans hb)).mpr hb
  have hM2 : M ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  rwa [hl, mul_pow, hM2] at hsq

/-- Zero padding gives a strict upper bound using the six-setting value. -/
lemma R_five_sq_lt_four (hsix : R 6 = 6 / √10) : R 5 ^ 2 < 4 := by
  obtain ⟨x, hx, hmax⟩ := (isGreatest_R 5).1
  have h := extend_perpendicular hx 0 (by simp)
  rw [norm_zero, zero_add, hmax, hsix, div_pow, Real.sq_sqrt (by norm_num)] at h
  linarith

/-- Any maximizing quintuple spans all three dimensions. -/
lemma full_span_of_optimal (hsix : R 6 = 6 / √10)
    {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hx : maxSignedSum x ≤ 1)
    (hmax : normSum x = R 5) : Submodule.span ℝ (Set.range x) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  by_contra h
  obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
  have ho (j : Fin 5) : ⟪w, x j⟫ = 0 := by
    have hj : x j ∈ Submodule.span ℝ (Set.range x) :=
      Submodule.subset_span (Set.mem_range_self j)
    unfold w
    rw [real_inner_smul_left, Submodule.inner_left_of_mem_orthogonal hj hv, mul_zero]
  have ht := extend_perpendicular hx w ho
  rw [hw, hmax, hsix, div_pow, Real.sq_sqrt (by norm_num)] at ht
  have hle : R 5 ≤ 7 / 5 := by linarith only [ht, strict_comparison]
  have hp : 0 ≤ R 5 := by rw [← hmax]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq := (sq_le_sq₀ hp (by norm_num : (0 : ℝ) ≤ 7 / 5)).mpr hle
  linarith only [hsq, strict_comparison]

end QubitSettings.Five
