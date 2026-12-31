import QubitMeasurements.Basic

/-!
# The three triangular slacks for five vectors

The feasible family and exact cap in §5.1 of Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates*.
-/

namespace QubitSettings.Five

noncomputable section

private def vec (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]

/-- The unscaled family in (1.4). -/
def family (a b c d e : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![vec a b 0, vec a (-b) 0, vec c 0 d, vec c 0 (-d), vec 0 0 e]

private lemma vec_norm (x y z : ℝ) : ‖vec x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  simp [vec, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs]

lemma family_length (a b c d e : ℝ) (he : 0 ≤ e) :
    normSum (family a b c d e) = 2 * √(a ^ 2 + b ^ 2) + 2 * √(c ^ 2 + d ^ 2) + e := by
  simp [normSum, Fin.sum_univ_succ, family, vec_norm, Real.sqrt_sq he]
  ring

private def sign (ε : Fin 5 → ℤˣ) (i : Fin 5) : ℝ := ((ε i : ℤ) : ℝ)

private lemma sign_cases (ε : Fin 5 → ℤˣ) (i : Fin 5) :
    sign ε i = 1 ∨ sign ε i = -1 := by
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [sign, h]

private lemma sign_sq (ε : Fin 5 → ℤˣ) (i : Fin 5) : sign ε i ^ 2 = 1 := by
  rcases sign_cases ε i with h | h <;> rw [h] <;> norm_num

/-- A triangle slack in the sign convention of (5.1). -/
def triangle (ε : Fin 5 → ℤˣ) (i j k : Fin 5) : ℝ :=
  (sign ε k - sign ε i - sign ε j) ^ 2 - 1

lemma triangle_nonneg (ε : Fin 5 → ℤˣ) (i j k : Fin 5) : 0 ≤ triangle ε i j k := by
  unfold triangle
  rcases sign_cases ε i with hi | hi <;> rcases sign_cases ε j with hj | hj <;>
    rcases sign_cases ε k with hk | hk <;> norm_num [hi, hj, hk]

private lemma sum_sq (a b c d e : ℝ) (ε : Fin 5 → ℤˣ) :
    ‖∑ i, ε i • family a b c d e i‖ ^ 2 =
      (a * (sign ε 0 + sign ε 1) + c * (sign ε 2 + sign ε 3)) ^ 2 +
      (b * (sign ε 0 - sign ε 1)) ^ 2 +
      (d * (sign ε 2 - sign ε 3) + e * sign ε 4) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_succ, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, family, vec,
    Real.norm_eq_abs, sign]
  ring

set_option maxHeartbeats 800000 in
/-- The full slack identity (5.2) on all 32 signs. -/
lemma deficit {a b c d e : ℝ} (hb : b ^ 2 = a ^ 2 + 2 * a * c)
    (hc : c ^ 2 = d ^ 2 + d * e) (ε : Fin 5 → ℤˣ) :
    4 * (a + c) ^ 2 + e ^ 2 - ‖∑ i, ε i • family a b c d e i‖ ^ 2 =
      a * c * (triangle ε 0 1 3 + triangle ε 0 1 2) + d * e * triangle ε 3 4 2 := by
  rw [sum_sq]
  unfold triangle
  linear_combination
    -(a ^ 2 + b ^ 2 + 2 * a * c) * (sign_sq ε 0 + sign_sq ε 1)
    - (c ^ 2 + d ^ 2 + a * c + d * e) * (sign_sq ε 2 + sign_sq ε 3)
    - (e ^ 2 + d * e) * sign_sq ε 4
    + 2 * (sign ε 0 * sign ε 1 - 1) * hb
    + 2 * (1 - sign ε 2 * sign ε 3) * hc

/-- The all-plus sign attains the cap. -/
lemma family_cap {a b c d e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hb : b ^ 2 = a ^ 2 + 2 * a * c) (hcd : c ^ 2 = d ^ 2 + d * e) :
    maxSignedSum (family a b c d e) = √(4 * (a + c) ^ 2 + e ^ 2) := by
  apply le_antisymm
  · refine maxSignedSum_le_iff.mpr fun ε => ?_
    apply Real.le_sqrt_of_sq_le
    apply sub_nonneg.mp
    rw [deficit hb hcd]
    exact add_nonneg (mul_nonneg (mul_nonneg ha hc)
      (add_nonneg (triangle_nonneg ..) (triangle_nonneg ..)))
      (mul_nonneg (mul_nonneg hd he) (triangle_nonneg ..))
  · have h := maxSignedSum_le_iff.mp (le_refl (maxSignedSum (family a b c d e))) 1
    have h₁ := deficit hb hcd 1
    norm_num [triangle, sign] at h₁
    rw [sub_eq_zero.mp h₁, Real.sqrt_sq (norm_nonneg _)]
    simpa using h

end
end QubitSettings.Five
