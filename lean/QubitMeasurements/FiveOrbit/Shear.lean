import QubitMeasurements.Five.Witness

/-!
# Rigidity of the five-setting witness under linear maps

For the tuple in (1.4) of Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*, the five column lengths leave
only the mixed term between the second and third axes undetermined.
Two signed sums in the second group of §5.5 force that term to vanish.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five.Orbit

local notation "E" => EuclideanSpace ℝ (Fin 3)

private noncomputable def vec (p q r : ℝ) : E := WithLp.toLp 2 ![p, q, r]

private lemma vec_sq (p q r : ℝ) : ‖vec p q r‖ ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [vec, Fin.sum_univ_three, Real.norm_eq_abs]

private noncomputable def changeSq (A : E →ₗ[ℝ] E) (p q r : ℝ) : ℝ :=
  ‖A (vec p q r)‖ ^ 2 - ‖vec p q r‖ ^ 2

private lemma coefficients (A : E →ₗ[ℝ] E) :
    ∃ X Y Z U V W : ℝ, ∀ p q r, changeSq A p q r =
      p ^ 2 * X + q ^ 2 * Y + r ^ 2 * Z + p * q * U + p * r * V + q * r * W := by
  let x := vec 1 0 0
  let y := vec 0 1 0
  let z := vec 0 0 1
  refine ⟨‖A x‖ ^ 2 - 1, ‖A y‖ ^ 2 - 1, ‖A z‖ ^ 2 - 1,
    2 * ⟪A x, A y⟫, 2 * ⟪A x, A z⟫, 2 * ⟪A y, A z⟫, ?_⟩
  intro p q r
  have h : vec p q r = p • x + q • y + r • z := by
    ext i
    fin_cases i <;> simp [vec, x, y, z]
  rw [changeSq, vec_sq, h]
  simp only [map_add, map_smul, norm_add_sq_real, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private lemma zero_form {f : ℝ → ℝ → ℝ → ℝ} {a b c d e X Y Z U V W : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h : ∀ p q r, f p q r =
      p ^ 2 * X + q ^ 2 * Y + r ^ 2 * Z + p * q * U + p * r * V + q * r * W)
    (h₀ : f a b 0 = 0) (h₁ : f a (-b) 0 = 0) (h₂ : f c 0 d = 0)
    (h₃ : f c 0 (-d) = 0) (h₄ : f 0 0 e = 0)
    (hp : f (2 * c) (2 * b) e ≤ 0) (hm : f (2 * c) (2 * b) (-e) ≤ 0) :
    ∀ p q r, f p q r = 0 := by
  rw [h] at h₀ h₁ h₂ h₃ h₄ hp hm
  have hZ : Z = 0 := by
    apply mul_left_cancel₀ (show e ^ 2 ≠ 0 by positivity)
    linarith only [h₄]
  rw [hZ] at h₂ h₃
  have hX : X = 0 := by
    apply mul_left_cancel₀ (show c ^ 2 ≠ 0 by positivity)
    linarith only [h₂, h₃]
  have hV : V = 0 := by
    apply mul_left_cancel₀ (show c * d ≠ 0 by positivity)
    linarith only [h₂, h₃]
  rw [hX] at h₀ h₁
  have hY : Y = 0 := by
    apply mul_left_cancel₀ (show b ^ 2 ≠ 0 by positivity)
    linarith only [h₀, h₁]
  have hU : U = 0 := by
    apply mul_left_cancel₀ (show a * b ≠ 0 by positivity)
    linarith only [h₀, h₁]
  have hW : W = 0 := by
    rw [hX, hY, hZ, hU, hV] at hp hm
    apply mul_left_cancel₀ (show b * e ≠ 0 by positivity)
    linarith only [hp, hm]
  intro p q r
  simp [h, hX, hY, hZ, hU, hV, hW]

private lemma raw_lengths {A : E →ₗ[ℝ] E} (hl : ∀ i, ‖A (witness i)‖ = ‖witness i‖)
    (i : Fin 5) : ‖A (family a b c d e i)‖ ^ 2 - ‖family a b c d e i‖ ^ 2 = 0 := by
  have h := hl i
  rw [witness, map_smul, norm_smul, norm_smul] at h
  have he := mul_left_cancel₀ (norm_ne_zero_iff.mpr (inv_pos.mpr cap_pos).ne') h
  rw [he, sub_self]

private lemma raw_cap {A : E →ₗ[ℝ] E}
    (hc : maxSignedSum (fun i => A (witness i)) ≤ 1) (ε : Fin 5 → ℤˣ) :
    ‖A (∑ i, ε i • family a b c d e i)‖ ^ 2 ≤ 4 * t ^ 2 + e ^ 2 := by
  let M := √(4 * t ^ 2 + e ^ 2)
  have hM : 0 < M := cap_pos
  have he : (∑ i, ε i • A (witness i)) = M⁻¹ • A (∑ i, ε i • family a b c d e i) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [witness, map_smul, map_zsmul_unit]
    exact smul_comm _ _ _
  have h := maxSignedSum_le_iff.mp hc ε
  rw [he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hM).le, ← div_eq_inv_mul,
    div_le_iff₀ hM, one_mul] at h
  have hm : M ^ 2 = 4 * t ^ 2 + e ^ 2 := Real.sq_sqrt (by positivity)
  exact ((sq_le_sq₀ (norm_nonneg _) hM.le).mpr h).trans_eq hm

private lemma shear_caps {A : E →ₗ[ℝ] E} (hc : maxSignedSum (fun i => A (witness i)) ≤ 1) :
    changeSq A (2 * c) (2 * b) e ≤ 0 ∧ changeSq A (2 * c) (2 * b) (-e) ≤ 0 := by
  have hcols : family a b c d e =
      ![vec a b 0, vec a (-b) 0, vec c 0 d, vec c 0 (-d), vec 0 0 e] := rfl
  have he : (∑ i, (![1, -1, 1, 1, 1] : Fin 5 → ℤˣ) i • family a b c d e i) =
      vec (2 * c) (2 * b) e ∧
      (∑ i, (![1, -1, 1, 1, -1] : Fin 5 → ℤˣ) i • family a b c d e i) =
      vec (2 * c) (2 * b) (-e) := by
    constructor <;> ext k <;> fin_cases k <;>
      simp [hcols, vec, Fin.sum_univ_succ, Units.smul_def] <;> ring
  have hp := raw_cap hc ![1, -1, 1, 1, 1]
  have hm := raw_cap hc ![1, -1, 1, 1, -1]
  rw [he.1] at hp
  rw [he.2] at hm
  rw [changeSq, changeSq, vec_sq, vec_sq]
  constructor <;> linarith only [hp, hm, b_sq]

/-- A linear image of the witness preserving its five lengths and its cap
is the image under one common orthogonal map. -/
theorem witness_rigid (A : E →ₗ[ℝ] E) (hl : ∀ i, ‖A (witness i)‖ = ‖witness i‖)
    (hc : maxSignedSum (fun i => A (witness i)) ≤ 1) :
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ i, O (witness i) = A (witness i) := by
  have hb : 0 < b := Real.sqrt_pos.mpr (by
    have h : c < t := sub_pos.mp a_pos
    exact sub_pos.mpr ((sq_lt_sq₀ c_pos.le t_pos.le).mpr h))
  have hd : 0 < d := pow_pos z_pos 2
  obtain ⟨X,Y,Z,U,V,W,h⟩ := coefficients A
  obtain ⟨hp,hm⟩ := shear_caps hc
  have hz := zero_form a_pos hb c_pos hd e_pos h (raw_lengths hl 0) (raw_lengths hl 1)
    (raw_lengths hl 2) (raw_lengths hl 3) (raw_lengths hl 4) hp hm
  have hnorm (w : E) : ‖A w‖ = ‖w‖ := by
    have he : vec (w 0) (w 1) (w 2) = w := by ext i; fin_cases i <;> rfl
    have hs := hz (w 0) (w 1) (w 2)
    rw [changeSq, he] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hs)
  let T : E →ₗᵢ[ℝ] E := ⟨A, hnorm⟩
  have hs : Function.Surjective T := LinearMap.surjective_of_injective
    (f := T.toLinearMap) T.injective
  exact ⟨LinearIsometryEquiv.ofSurjective T hs, fun _ => rfl⟩

end QubitSettings.Five.Orbit
