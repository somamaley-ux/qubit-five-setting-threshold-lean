import QubitMeasurements.Basic

/-!
# The bound `R_g ≤ √g`, with equality for `g ≤ 3`
-/

namespace QubitSettings

/-- Some signed sum satisfies `∑ᵢ ‖xᵢ‖² ≤ ‖∑ᵢ εᵢ xᵢ‖²`: choose the signs one at a time. -/
lemma exists_sum_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ {g : ℕ} (x : Fin g → E), ∃ ε : Fin g → ℤˣ, ∑ i, ‖x i‖ ^ 2 ≤ ‖∑ i, ε i • x i‖ ^ 2
  | 0, _ => ⟨1, by simp⟩
  | g + 1, x => by
    obtain ⟨ε, hε⟩ := exists_sum_sq_le (fun i : Fin g => x i.succ)
    set y := ∑ i, ε i • x i.succ with hy
    have h1 := norm_add_sq_real (x 0) y
    have h2 := norm_add_sq_real (-x 0) y
    rw [inner_neg_left, norm_neg] at h2
    rcases le_total 0 (inner ℝ (x 0) y) with h | h
    · refine ⟨Fin.cons 1 ε, ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_smul, ← hy]
      linarith
    · refine ⟨Fin.cons (-1) ε, ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Units.neg_smul, one_smul, ← hy]
      linarith

/-- `R_g ≤ √g` for every `g`. -/
theorem R_le_sqrt (g : ℕ) : R g ≤ √g := by
  obtain ⟨x, hx, hL⟩ := (isGreatest_R g).1
  obtain ⟨ε, hε⟩ := exists_sum_sq_le x
  have h1 := maxSignedSum_le_iff.1 hx ε
  have h2 : ‖∑ i, ε i • x i‖ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa using this
  have h3 : normSum x ^ 2 ≤ g * ∑ i, ‖x i‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin g => (1 : ℝ)) (fun i => ‖x i‖)
    simpa [normSum] using this
  rw [← hL]
  refine Real.le_sqrt_of_sq_le (h3.trans ?_)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith

/-- `R_g = √g` for `g ≤ 3`, attained at orthogonal vectors of length `1/√g`. -/
theorem R_eq_sqrt {g : ℕ} (hg : g ≤ 3) : R g = √g := by
  refine le_antisymm (R_le_sqrt g) ?_
  rcases Nat.eq_zero_or_pos g with rfl | hpos
  · have := (isGreatest_R 0).2 ⟨0, maxSignedSum_le_iff.2 fun ε => by simp, rfl⟩
    simpa [normSum] using this
  have hg0 : (0 : ℝ) < g := Nat.cast_pos.2 hpos
  have hs : (0 : ℝ) < √g := Real.sqrt_pos.2 hg0
  have hsq : √(g : ℝ) ^ 2 = g := Real.sq_sqrt hg0.le
  let v : Fin g → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single (Fin.castLE hg i) 1
  have hv : Orthonormal ℝ v :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).comp _ (Fin.castLE_injective hg)
  have hn : ∀ i, ‖v i‖ = 1 := hv.1
  refine (isGreatest_R g).2 ⟨fun i => (√g)⁻¹ • v i, maxSignedSum_le_iff.2 fun ε => ?_, ?_⟩
  · have h1 : ∑ i, ε i • (√g)⁻¹ • v i = ∑ i, (((ε i : ℤ) : ℝ) * (√g)⁻¹) • v i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    have h2 : ‖∑ i, ε i • (√g)⁻¹ • v i‖ ^ 2 = 1 := by
      rw [h1, ← real_inner_self_eq_norm_sq, hv.inner_sum]
      have h5 : (√(g : ℝ))⁻¹ * (√(g : ℝ))⁻¹ = (g : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hg0.le]
      have h3 : ∀ i, (((ε i : ℤ) : ℝ) * (√g)⁻¹) * (((ε i : ℤ) : ℝ) * (√g)⁻¹) = (g : ℝ)⁻¹ := by
        intro i
        have h6 : ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
        linear_combination (√(g : ℝ))⁻¹ * (√(g : ℝ))⁻¹ * h6 + h5
      simp only [conj_trivial, h3]
      simp [hg0.ne']
    have h4 := norm_nonneg (∑ i, ε i • (√g)⁻¹ • v i)
    nlinarith
  · simp only [normSum, norm_smul, hn, mul_one, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← div_eq_mul_inv, Real.div_sqrt]

end QubitSettings
