import QubitMeasurements.FiveOrbit.Saturation

/-!
# Recovering the optimizer in its own orthogonal frame

The equality cases of Maley §§5.3–5.4 fix the coordinates in (5.5)
including their scale. The isometry obtained from the Gram entries is
kept throughout.
-/

namespace QubitSettings.Five.Orbit

local notation "V" => EuclideanSpace ℝ (Fin 3)

private lemma scale_coordinates {A B C D E K m r : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hE : 0 < E) (hr : 0 < r)
    (hm : m = C + C) (hK : K = m + 2 * A)
    (hb : B * B = A * (A + m)) (hc : C * C = D * (D + E))
    (hrm : r ^ 2 = m ^ 2 + E ^ 2)
    (hKt : K = 2 * t * r) (hmc : m = 2 * c * r) (hEe : E = e * r) :
    A = r * a ∧ B = r * b ∧ C = r * c ∧ D = r * d ∧ E = r * e := by
  have hA : A = r * a := by unfold a; linarith only [hK, hKt, hmc]
  have hd : r = E + 2 * D := by
    apply (sq_eq_sq₀ hr.le (by positivity)).mp
    rw [hrm, hm]
    linarith only [hc]
  refine ⟨hA, ?_, by linarith only [hmc, hm], ?_, hEe.trans (mul_comm _ _)⟩
  · have hbn : 0 ≤ b := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hB.le (mul_nonneg hr.le hbn)).mp
    rw [pow_two, hb, hA, hmc, mul_pow, b_sq]
    unfold a
    ring
  · unfold d
    unfold e at hEe
    linarith only [hd, hEe]

private lemma family_scaled (r : ℝ) (i : Fin 5) :
    family (r * a) (r * b) (r * c) (r * d) (r * e) i = r • family a b c d e i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (mul_zero r).symm | exact (mul_neg r b).symm | exact (mul_neg r d).symm

/-- A maximizing tuple in the canonical three-normal form is a common
orthogonal image of the exact normalized witness. -/
theorem canonical {x : Fin 5 → V} (hf : maxSignedSum x ≤ 1)
    (hl : normSum x = R 5) (hg : ThreeNormals x) :
    ∃ O : V ≃ₗᵢ[ℝ] V, ∀ i, O (x i) = witness i := by
  obtain ⟨α, β, δ, hα, hβ, hδ, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hg
  obtain ⟨A, B, B', C, C', D, hA, hB, _, hC, hC', hD, he, hb, hc, h₁, h₂, h₃, h₄,
      hsum, O, o₁, o₂, o₃, o₄, o₅⟩ :=
    framed_coordinates_of_gram hα hβ hδ h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  let m := C + C'
  let K := √((m + 2 * A) ^ 2 + (B - B') ^ 2)
  let r := √(m ^ 2 + ‖x 4‖ ^ 2)
  have hm : 0 < m := add_pos hC hC'
  have hK : 0 < K := by unfold K; positivity
  have hr : 0 < r := by unfold r; positivity
  have hk₂ : K ^ 2 = (m + 2 * A) ^ 2 + (B - B') ^ 2 := Real.sq_sqrt (by positivity)
  have hrm : r ^ 2 = m ^ 2 + ‖x 4‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hmk : m < K := by
    have h : m + 2 * A ≤ K := (sq_le_sq₀ (by positivity) hK.le).mp
      (by rw [hk₂]; exact le_add_of_nonneg_right (sq_nonneg _))
    linarith
  have hcap : K ^ 2 + ‖x 4‖ ^ 2 ≤ 1 := by
    have hs : ‖x 0 + x 1 + x 2 + x 3 + x 4‖ ≤ 1 := by
      simpa [Fin.sum_univ_succ, add_assoc] using maxSignedSum_le_iff.mp hf 1
    rw [hk₂, show m = C + C' from rfl, ← hsum]
    simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hs
  have head := first_pair hA hm hK (norm_nonneg _) (norm_nonneg _) hb h₁ h₂ hk₂
  have tail := second_pair hD he hr (norm_nonneg _) (norm_nonneg _) hc h₃ h₄ rfl hrm
  obtain ⟨hcap', hl₁, hl₂, hmax⟩ := saturation hm hmk he hr hrm hcap head.1 tail.1
    (by simpa [normSum, Fin.sum_univ_succ, add_assoc] using hl)
  have hBB := head.2.mp hl₁
  have hCC := tail.2.mp hl₂
  have hKa : K = m + 2 * A := (sq_eq_sq₀ hK.le (by positivity)).mp
    (by rw [hk₂, hBB]; ring)
  obtain ⟨hKt, hmc, hEe, hscale⟩ := optimal_parameters hm hmk he hr hrm hcap' hmax
  have hmC : m = C + C := congrArg (C + ·) hCC.symm
  change B * B' = A * (A + m) at hb
  rw [← hBB] at hb
  rw [← hCC] at hc
  obtain ⟨ha, hb', hc', hd, he'⟩ :=
    scale_coordinates hB hD he hr hmC hKa hb hc hrm hKt hmc hEe
  rw [← hBB] at o₂
  rw [← hCC] at o₄
  rw [ha, hb'] at o₁ o₂
  rw [hc', hd] at o₃ o₄
  rw [he'] at o₅
  refine ⟨O, fun i => ?_⟩
  rw [witness, ← hscale, ← family_scaled]
  fin_cases i
  · exact o₁
  · exact o₂
  · exact o₃
  · exact o₄
  · exact o₅

end QubitSettings.Five.Orbit
