import QubitMeasurements.Five.Pairs

/-!
# The three-normal geometry

Section 5.3 of Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*. The input consists only of the
off-diagonal Gram entries for the three normals in (5.1).
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma frame_inner {X Y Z : E} (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1)
    (hxy : ⟪X, Y⟫ = 0) (hxz : ⟪X, Z⟫ = 0) (hyz : ⟪Y, Z⟫ = 0) (u v : E) :
    ⟪u, v⟫ = ⟪u, X⟫ * ⟪v, X⟫ + ⟪u, Y⟫ * ⟪v, Y⟫ + ⟪u, Z⟫ * ⟪v, Z⟫ := by
  have ho : Orthonormal ℝ ![X, Y, Z] := by
    simp [orthonormal_vecCons_iff, Fin.forall_fin_succ, hx, hy, hz, hxy, hxz, hyz]
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have h := (OrthonormalBasis.mk ho hs.ge).sum_inner_mul_inner u v
  rw [OrthonormalBasis.coe_mk, Fin.sum_univ_three] at h
  change ⟪u, X⟫ * ⟪X, v⟫ + ⟪u, Y⟫ * ⟪Y, v⟫ + ⟪u, Z⟫ * ⟪Z, v⟫ = ⟪u, v⟫ at h
  rw [real_inner_comm v X, real_inner_comm v Y, real_inner_comm v Z] at h
  exact h.symm

private lemma unit_norm {x : E} (h : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

set_option maxHeartbeats 800000 in
/-- Coordinates of the two pairs in the frame determined by the Gram entries.
The two transverse components of the first pair and the two common-axis
components of the second pair are still allowed to differ. -/
lemma framed_coordinates_of_gram {x₁ x₂ x₃ x₄ x₅ : EuclideanSpace ℝ (Fin 3)} {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (g12 : ⟪x₁, x₂⟫ = -(α + β)) (g13 : ⟪x₁, x₃⟫ = β) (g14 : ⟪x₁, x₄⟫ = α)
    (g15 : ⟪x₁, x₅⟫ = 0) (g23 : ⟪x₂, x₃⟫ = β) (g24 : ⟪x₂, x₄⟫ = α)
    (g25 : ⟪x₂, x₅⟫ = 0) (g34 : ⟪x₃, x₄⟫ = δ) (g35 : ⟪x₃, x₅⟫ = δ)
    (g45 : ⟪x₄, x₅⟫ = -δ) :
    ∃ a b₁ b₂ c₁ c₂ d : ℝ,
      0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < d ∧ 0 < ‖x₅‖ ∧
      b₁ * b₂ = a * (a + (c₁ + c₂)) ∧ c₁ * c₂ = d * (d + ‖x₅‖) ∧
      ‖x₁‖ ^ 2 = a ^ 2 + b₁ ^ 2 ∧ ‖x₂‖ ^ 2 = a ^ 2 + b₂ ^ 2 ∧
      ‖x₃‖ ^ 2 = c₁ ^ 2 + d ^ 2 ∧ ‖x₄‖ ^ 2 = c₂ ^ 2 + d ^ 2 ∧
      ‖x₁ + x₂ + x₃ + x₄ + x₅‖ ^ 2 =
        ((c₁ + c₂) + 2 * a) ^ 2 + (b₁ - b₂) ^ 2 + ‖x₅‖ ^ 2 ∧
      ∃ O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        O x₁ = WithLp.toLp 2 ![a, b₁, 0] ∧ O x₂ = WithLp.toLp 2 ![a, -b₂, 0] ∧
        O x₃ = WithLp.toLp 2 ![c₁, 0, d] ∧ O x₄ = WithLp.toLp 2 ![c₂, 0, -d] ∧
        O x₅ = WithLp.toLp 2 ![0, 0, ‖x₅‖] := by
  have he : 0 < ‖x₅‖ := norm_pos_iff.mpr (by
    intro h
    rw [h, inner_zero_right] at g35
    exact hδ.ne g35)
  -- Project the third column away from the fifth, without dividing by its length.
  let A := ‖x₅‖ ^ 2 • x₃ - δ • x₅
  let B := x₁ - x₂
  have h1A : 0 < ⟪x₁, A⟫ := by
    simp only [A, inner_sub_right, real_inner_smul_right, g13, g15, mul_zero, sub_zero]
    positivity
  have h1B : 0 < ⟪x₁, B⟫ := by
    rw [show B = x₁ - x₂ from rfl, inner_sub_right, real_inner_self_eq_norm_sq, g12]
    linarith [sq_nonneg ‖x₁‖]
  have h2B : ⟪x₂, B⟫ < 0 := by
    rw [show B = x₁ - x₂ from rfl, inner_sub_right, real_inner_comm x₁ x₂, g12,
        real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖x₂‖]
  have hA : 0 < ‖A‖ := norm_pos_iff.mpr (by
    intro h
    rw [h, inner_zero_right] at h1A
    exact lt_irrefl _ h1A)
  have hB : 0 < ‖B‖ := norm_pos_iff.mpr (by
    intro h
    rw [h, inner_zero_right] at h1B
    exact lt_irrefl _ h1B)
  have hBA : ⟪B, A⟫ = 0 := by
    simp [A, B, inner_sub_right, real_inner_smul_right, inner_sub_left, g13, g23, g15, g25]
  have hA5 : ⟪A, x₅⟫ = 0 := by
    simp [A, inner_sub_left, real_inner_smul_left, g35, mul_comm]
  have hB5 : ⟪B, x₅⟫ = 0 := by simp [B, inner_sub_left, g15, g25]
  let X := ‖A‖⁻¹ • A
  let Y := ‖B‖⁻¹ • B
  let Z := ‖x₅‖⁻¹ • x₅
  have hXY : ⟪X, Y⟫ = 0 := by
    simp [X, Y, real_inner_smul_right, real_inner_smul_left, real_inner_comm B A, hBA]
  have hXZ : ⟪X, Z⟫ = 0 := by
    simp [X, Z, real_inner_smul_right, real_inner_smul_left, hA5]
  have hYZ : ⟪Y, Z⟫ = 0 := by
    simp [Y, Z, real_inner_smul_right, real_inner_smul_left, hB5]
  have h := frame_inner (unit_norm hA) (unit_norm hB) (unit_norm he) hXY hXZ hYZ
  change ∀ u v : E, ⟪u, v⟫ =
    ⟪u, X⟫ * ⟪v, X⟫ + ⟪u, Y⟫ * ⟪v, Y⟫ + ⟪u, Z⟫ * ⟪v, Z⟫ at h
  have hn (v : E) : ‖v‖ ^ 2 = ⟪v, X⟫ ^ 2 + ⟪v, Y⟫ ^ 2 + ⟪v, Z⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, h v v]
    simp only [pow_two]
  have h2X : ⟪x₂, X⟫ = ⟪x₁, X⟫ := by
    symm
    rw [← sub_eq_zero, ← inner_sub_left]
    change ⟪B, ‖A‖⁻¹ • A⟫ = 0
    rw [real_inner_smul_right, hBA, mul_zero]
  have h5X : ⟪x₅, X⟫ = 0 := by
    simp [X, real_inner_smul_right, real_inner_comm A x₅, hA5]
  have h3Y : ⟪x₃, Y⟫ = 0 := by
    rw [real_inner_comm Y x₃]
    simp [Y, B, real_inner_smul_left, inner_sub_left, g13, g23]
  have h4Y : ⟪x₄, Y⟫ = 0 := by
    rw [real_inner_comm Y x₄]
    simp [Y, B, real_inner_smul_left, inner_sub_left, g14, g24]
  have h5Y : ⟪x₅, Y⟫ = 0 := by
    simp [Y, real_inner_smul_right, real_inner_comm B x₅, hB5]
  have h1Z : ⟪x₁, Z⟫ = 0 := by simp [Z, real_inner_smul_right, g15]
  have h2Z : ⟪x₂, Z⟫ = 0 := by simp [Z, real_inner_smul_right, g25]
  have h4Z : ⟪x₄, Z⟫ = -⟪x₃, Z⟫ := by simp [Z, real_inner_smul_right, g45, g35]
  have h5Z : ⟪x₅, Z⟫ = ‖x₅‖ := by
    simp only [Z, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have ha : 0 < ⟪x₁, X⟫ := by
    rw [show X = ‖A‖⁻¹ • A from rfl, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hA) h1A
  have hb₁ : 0 < ⟪x₁, Y⟫ := by
    rw [show Y = ‖B‖⁻¹ • B from rfl, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hB) h1B
  have hb₂ : 0 < -⟪x₂, Y⟫ := by
    rw [show Y = ‖B‖⁻¹ • B from rfl, real_inner_smul_right]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hB) h2B)
  have hd : 0 < ⟪x₃, Z⟫ := by
    rw [show Z = ‖x₅‖⁻¹ • x₅ from rfl, real_inner_smul_right, g35]
    positivity
  rw [h x₁ x₃, h3Y, h1Z, mul_zero, zero_mul, add_zero, add_zero] at g13
  rw [h x₁ x₄, h4Y, h1Z, mul_zero, zero_mul, add_zero, add_zero] at g14
  rw [h x₁ x₂, h2X, h1Z, zero_mul, add_zero] at g12
  rw [h x₃ x₄, h3Y, h4Z, zero_mul, add_zero] at g34
  rw [h x₃ x₅, h5X, h5Y, h5Z, mul_zero, mul_zero, add_zero, zero_add] at g35
  have hc₁ := pos_of_mul_pos_right (g13.symm ▸ hβ : 0 < ⟪x₁, X⟫ * ⟪x₃, X⟫) ha.le
  have hc₂ := pos_of_mul_pos_right (g14.symm ▸ hα : 0 < ⟪x₁, X⟫ * ⟪x₄, X⟫) ha.le
  refine ⟨_, _, _, _, _, _, ha, hb₁, hb₂, hc₁, hc₂, hd, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -g12 - g13 - g14
  · linear_combination g34 - g35
  · rw [hn x₁, h1Z]
    ring
  · rw [hn x₂, h2X, h2Z]
    ring
  · rw [hn x₃, h3Y]
    ring
  · rw [hn x₄, h4Y, h4Z]
    ring
  · rw [hn]
    simp only [inner_add_left, h2X, h5X, h3Y, h4Y, h5Y, h1Z, h2Z, h4Z, h5Z]
    ring
  · have ho : Orthonormal ℝ ![X, Y, Z] := by
      have hx : ‖X‖ = 1 := unit_norm hA
      have hy : ‖Y‖ = 1 := unit_norm hB
      have hz : ‖Z‖ = 1 := unit_norm he
      simp [orthonormal_vecCons_iff, Fin.forall_fin_succ, hx, hy, hz, hXY, hXZ, hYZ]
    have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
    let F := OrthonormalBasis.mk ho hs.ge
    have repr (w : E) : F.repr w = WithLp.toLp 2 ![⟪w, X⟫, ⟪w, Y⟫, ⟪w, Z⟫] := by
      ext i
      rw [F.repr_apply_apply, real_inner_comm]
      simp only [F, OrthonormalBasis.coe_mk]
      fin_cases i <;> rfl
    refine ⟨F.repr, ?_⟩
    simp only [repr, h1Z, h2X, h2Z, h3Y, h4Y, h4Z, h5X, h5Y, h5Z, neg_neg, and_self]

/-- Forget the frame when only the optimal value is needed. -/
lemma coordinates_of_gram {x₁ x₂ x₃ x₄ x₅ : EuclideanSpace ℝ (Fin 3)} {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (g12 : ⟪x₁, x₂⟫ = -(α + β)) (g13 : ⟪x₁, x₃⟫ = β) (g14 : ⟪x₁, x₄⟫ = α)
    (g15 : ⟪x₁, x₅⟫ = 0) (g23 : ⟪x₂, x₃⟫ = β) (g24 : ⟪x₂, x₄⟫ = α)
    (g25 : ⟪x₂, x₅⟫ = 0) (g34 : ⟪x₃, x₄⟫ = δ) (g35 : ⟪x₃, x₅⟫ = δ)
    (g45 : ⟪x₄, x₅⟫ = -δ) :
    ∃ a b₁ b₂ c₁ c₂ d : ℝ,
      0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < d ∧ 0 < ‖x₅‖ ∧
      b₁ * b₂ = a * (a + (c₁ + c₂)) ∧ c₁ * c₂ = d * (d + ‖x₅‖) ∧
      ‖x₁‖ ^ 2 = a ^ 2 + b₁ ^ 2 ∧ ‖x₂‖ ^ 2 = a ^ 2 + b₂ ^ 2 ∧
      ‖x₃‖ ^ 2 = c₁ ^ 2 + d ^ 2 ∧ ‖x₄‖ ^ 2 = c₂ ^ 2 + d ^ 2 ∧
      ‖x₁ + x₂ + x₃ + x₄ + x₅‖ ^ 2 =
        ((c₁ + c₂) + 2 * a) ^ 2 + (b₁ - b₂) ^ 2 + ‖x₅‖ ^ 2 := by
  obtain ⟨a, b₁, b₂, c₁, c₂, d, ha, hb₁, hb₂, hc₁, hc₂, hd, he, hb, hc,
    h₁, h₂, h₃, h₄, hsum, _⟩ :=
    framed_coordinates_of_gram hα hβ hδ g12 g13 g14 g15 g23 g24 g25 g34 g35 g45
  exact ⟨a, b₁, b₂, c₁, c₂, d, ha, hb₁, hb₂, hc₁, hc₂, hd, he, hb, hc, h₁, h₂, h₃, h₄, hsum⟩

/-- Upper bounds for the two pairs, with the cap expressed using the all-plus sign. -/
lemma pair_bounds_of_gram {x₁ x₂ x₃ x₄ x₅ : EuclideanSpace ℝ (Fin 3)} {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (g12 : ⟪x₁, x₂⟫ = -(α + β)) (g13 : ⟪x₁, x₃⟫ = β) (g14 : ⟪x₁, x₄⟫ = α)
    (g15 : ⟪x₁, x₅⟫ = 0) (g23 : ⟪x₂, x₃⟫ = β) (g24 : ⟪x₂, x₄⟫ = α)
    (g25 : ⟪x₂, x₅⟫ = 0) (g34 : ⟪x₃, x₄⟫ = δ) (g35 : ⟪x₃, x₅⟫ = δ)
    (g45 : ⟪x₄, x₅⟫ = -δ) :
    ∃ K m r : ℝ, 0 < m ∧ m < K ∧ 0 < ‖x₅‖ ∧ 0 < r ∧ r ^ 2 = m ^ 2 + ‖x₅‖ ^ 2 ∧
      ‖x₁ + x₂ + x₃ + x₄ + x₅‖ ^ 2 = K ^ 2 + ‖x₅‖ ^ 2 ∧
      (‖x₁‖ + ‖x₂‖) ^ 2 ≤ 2 * K * (K - m) ∧
      (‖x₃‖ + ‖x₄‖) ^ 2 ≤ 2 * r * (r - ‖x₅‖) := by
  obtain ⟨a, b₁, b₂, c₁, c₂, d, ha, _, _, hc₁, hc₂, hd, he, hb, hc,
    h₁, h₂, h₃, h₄, hsum⟩ :=
    coordinates_of_gram hα hβ hδ g12 g13 g14 g15 g23 g24 g25 g34 g35 g45
  let m := c₁ + c₂
  let K := Real.sqrt ((m + 2 * a) ^ 2 + (b₁ - b₂) ^ 2)
  let r := Real.sqrt (m ^ 2 + ‖x₅‖ ^ 2)
  have hm : 0 < m := add_pos hc₁ hc₂
  have hK : 0 < K := by unfold K; positivity
  have hr : 0 < r := by unfold r; positivity
  have hcap : K ^ 2 = (m + 2 * a) ^ 2 + (b₁ - b₂) ^ 2 := Real.sq_sqrt (by positivity)
  have hrm : r ^ 2 = m ^ 2 + ‖x₅‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hmk : m + 2 * a ≤ K := (sq_le_sq₀ (by positivity) hK.le).mp (by
    rw [hcap]
    exact le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨K, m, r, hm, by linarith, he, hr, hrm, ?_, ?_, ?_⟩
  · rw [hcap]
    exact hsum
  · exact (first_pair ha hm hK (norm_nonneg _) (norm_nonneg _) hb h₁ h₂ hcap).1
  · exact (second_pair hd he hr (norm_nonneg _) (norm_nonneg _) hc h₃ h₄ rfl hrm).1

end QubitSettings.Five
