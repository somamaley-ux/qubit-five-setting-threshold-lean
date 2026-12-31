import QubitMeasurements.Basic
import QubitMeasurements.FourVectors
import QubitMeasurements.SixVectors

/-!
# The maximum for four and for six vectors
-/

namespace QubitSettings

/-- `maxSignedSum` agrees with the function `Mmax` of `FourVectors.lean`. -/
lemma maxSignedSum_eq_Mmax (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    maxSignedSum x = FourVec.Mmax x := by
  apply le_antisymm
  · refine maxSignedSum_le_iff.2 fun ε => ?_
    have h := FourVec.le_Mmax x (e := fun i => ((ε i : ℤ) : ℝ)) (fun i => by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h])
    simpa [Units.smul_def, Int.cast_smul_eq_zsmul] using h
  · refine FourVec.Mmax_le fun e he => ?_
    have h := maxSignedSum_le_iff.1 (le_refl (maxSignedSum x)) (fun i => if e i = 1 then 1 else -1)
    have hs : ∀ i, e i • x i = (if e i = 1 then (1 : ℤˣ) else -1) • x i := by
      intro i
      rcases he i with h' | h'
      · simp [h']
      · rw [h', if_neg (by norm_num)]; simp [Units.smul_def]
    simpa only [hs] using h

/-- For four vectors the maximum of `L` subject to `M ≤ 1` is `√13 / 2`. -/
theorem isGreatest_four :
    IsGreatest {r : ℝ | ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 3), maxSignedSum x ≤ 1 ∧ normSum x = r}
      (√13 / 2) := by
  obtain ⟨⟨x, hx, hv⟩, hub⟩ := FourVec.isGreatest_Lsum
  refine ⟨⟨x, (maxSignedSum_eq_Mmax x).trans_le hx, hv.symm⟩, ?_⟩
  rintro r ⟨y, hy, rfl⟩
  exact hub ⟨y, (maxSignedSum_eq_Mmax y).symm.trans_le hy, rfl⟩

/-- For six vectors the maximum of `L` subject to `M ≤ 1` is `6 / √10`. -/
theorem isGreatest_six :
    IsGreatest {r : ℝ | ∃ x : Fin 6 → EuclideanSpace ℝ (Fin 3), maxSignedSum x ≤ 1 ∧ normSum x = r}
      (6 / √10) := by
  have h10 : (0 : ℝ) < √10 := by positivity
  have h10' : √10 ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
  have h20' : √20 ^ 2 = (20 : ℝ) := Real.sq_sqrt (by norm_num)
  have h20 : (0 : ℝ) < √20 := by positivity
  refine ⟨⟨SixVec.xtetra, maxSignedSum_le_iff.2 fun ε => ?_, ?_⟩, ?_⟩
  · have hc : ∀ a, (∑ i, ε i • SixVec.xtetra i) a
        = (√20)⁻¹ * ((∑ i, (ε i : ℤ) * SixVec.tetra i a : ℤ) : ℝ) := by
      intro a
      simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, SixVec.xtetra, Finset.mul_sum,
        Int.cast_sum, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨zero_le_one, ?_⟩
    simp only [hc, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum, inv_pow, h20']
    have h : ((∑ a, (∑ i, (ε i : ℤ) * SixVec.tetra i a) ^ 2 : ℤ) : ℝ) ≤ 20 := by
      exact_mod_cast SixVec.tetra_bound ε
    push_cast at h ⊢
    linarith
  · have hn : ∀ i, ‖SixVec.xtetra i‖ = 1 / √10 := by
      intro i
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      congr 1
      simp only [SixVec.xtetra, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, h20', Fin.sum_univ_three]
      fin_cases i <;> simp [SixVec.tetra] <;> norm_num
    simp only [normSum, hn]
    simp; ring
  · rintro r ⟨x, hx, rfl⟩
    have h1 := SixVec.six_structural (maxSignedSum_le_iff.1 hx)
    have h2 : (∑ i, ‖x i‖) ^ 2 ≤ 6 * ∑ i, ‖x i‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 6 => (1 : ℝ)) (fun i => ‖x i‖)
      simpa using this
    rw [le_div_iff₀ h10]
    have h3 : (normSum x * √10) ^ 2 ≤ 6 ^ 2 := by
      rw [mul_pow, h10']; unfold normSum; linarith
    exact le_of_sq_le_sq h3 (by norm_num)

end QubitSettings
