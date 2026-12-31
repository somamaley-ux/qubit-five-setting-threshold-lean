import QubitMeasurements.Basic

/-!
# A weighted frame and its residual

For Maley's active-contact estimate (§3), project a velocity onto the motions
induced by linear endomorphisms. The inverse frame operator gives both a
reconstruction formula and the dimension term in the second variation.
-/

namespace QubitSettings.Five.Frame

open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => Fin 5 → E

noncomputable def synth (x y : V) : E →ₗ[ℝ] E where
  toFun v := ∑ i, (⟪v, x i⟫ / ‖x i‖) • y i
  map_add' u v := by simp [inner_add_left, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp [real_inner_smul_left, mul_div_assoc, Finset.smul_sum, smul_smul]

def Reconstructs (x : V) (T : E →ₗ[ℝ] E) : Prop :=
  ∀ v, ∑ i, (⟪T v, x i⟫ / ‖x i‖) • x i = v

private lemma energy_zero {x : V} (hn : ∀ i, x i ≠ 0) {a : Fin 5 → ℝ}
    (h : ∑ i, a i ^ 2 / ‖x i‖ = 0) : ∀ i, a i = 0 := by
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => div_nonneg (sq_nonneg (a i)) (norm_nonneg (x i)))).mp h
  intro i
  have hi := ht i (Finset.mem_univ i)
  simpa [(norm_pos_iff.mpr (hn i)).ne'] using hi

lemma inverse_exists {x : V} (hn : ∀ i, x i ≠ 0)
    (hx : Submodule.span ℝ (Set.range x) = ⊤) :
    ∃ T, Reconstructs x T := by
  have hi : Function.Injective (synth x x) := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have he : ∑ i, ⟪v, x i⟫ ^ 2 / ‖x i‖ = 0 := by
      have h := congrArg (fun z => ⟪v, z⟫) hv
      simpa [synth, inner_sum, real_inner_smul_right, div_mul_eq_mul_div, sq] using h
    have ho : ∀ u ∈ Submodule.span ℝ (Set.range x), ⟪v, u⟫ = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact energy_zero hn he i
      | zero => exact inner_zero_right _
      | add _ _ _ _ a b => rw [inner_add_right, a, b, add_zero]
      | smul r _ _ a => rw [real_inner_smul_right, a, mul_zero]
    exact inner_self_eq_zero.mp (ho v (by rw [hx]; trivial))
  let e := LinearEquiv.ofBijective (synth x x)
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨e.symm.toLinearMap, fun v => e.apply_symm_apply v⟩

lemma trace_eq {x : V} {T : E →ₗ[ℝ] E} (h : Reconstructs x T) :
    ∑ i, ⟪x i, T (x i)⟫ / ‖x i‖ = 3 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have expand (u : E) :
      ∑ j, ⟪T (b j), u⟫ / ‖u‖ * ⟪b j, u⟫ = ⟪u, T u⟫ / ‖u‖ := by
    have he := congrArg (fun v => ⟪T v, u⟫) (b.sum_repr' u)
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left] at he
    rw [real_inner_comm (T u) u, ← he, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [← expand]
  rw [Finset.sum_comm]
  have unit (j : Fin 3) : ∑ i, ⟪T (b j), x i⟫ / ‖x i‖ * ⟪b j, x i⟫ = 1 := by
    have he := congrArg (fun v => ⟪b j, v⟫) (h (b j))
    simpa only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 j, one_pow] using he
  simp [unit]

lemma energy_pos {x w : V} (hn : ∀ i, x i ≠ 0) (hw : ¬∀ i, w i = 0) :
    0 < ∑ i, ‖w i‖ ^ 2 / ‖x i‖ := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (norm_nonneg _)) fun h => hw ?_
  exact fun i => norm_eq_zero.mp (energy_zero hn h.symm i)

private lemma weighted_cauchy {x : V} (hn : ∀ i, x i ≠ 0) (w : V) (r : Fin 5 → ℝ) :
    ‖∑ i, r i • w i‖ ^ 2 ≤ (∑ i, ‖w i‖ ^ 2 / ‖x i‖) * ∑ i, ‖x i‖ * r i ^ 2 := by
  let a i := ‖w i‖ / Real.sqrt ‖x i‖
  let b i := Real.sqrt ‖x i‖ * |r i|
  have ab (i) : ‖r i • w i‖ = a i * b i := by
    have hp := (Real.sqrt_pos.2 (norm_pos_iff.2 (hn i))).ne'
    rw [norm_smul, Real.norm_eq_abs]
    unfold a b
    field_simp
  have ha (i) : a i ^ 2 = ‖w i‖ ^ 2 / ‖x i‖ := by
    unfold a
    rw [div_pow,
      Real.sq_sqrt (norm_nonneg _)]
  have hb (i) : b i ^ 2 = ‖x i‖ * r i ^ 2 := by
    unfold b
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), sq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [ab, ← ha, ← hb]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ a b

/-- Residual Cauchy bound for a signed sum. The term subtracted from the
length sum is also the quadratic form used in the correcting acceleration. -/
lemma residual_bound {x : V} (hn : ∀ i, x i ≠ 0) {T : E →ₗ[ℝ] E}
    (ht : Reconstructs x T) (y : V) (ε : Fin 5 → ℤˣ) :
    let A := (synth x y).comp T
    let X := ∑ i, ε i • x i
    let Y := ∑ i, ε i • y i
    ‖Y - A X‖ ^ 2 ≤ (∑ i, ‖y i - A (x i)‖ ^ 2 / ‖x i‖) * (normSum x - ⟪X, T X⟫) := by
  intro A X Y
  let s := fun i => ((ε i : ℤ) : ℝ)
  let c := fun i => ⟪T X, x i⟫ / ‖x i‖
  let r := fun i => s i - c i
  have ss (v : V) : ∑ i, s i • v i = ∑ i, ε i • v i := by
    simp only [s, Units.smul_def, Int.cast_smul_eq_zsmul]
  have hr (v : V) : ∑ i, r i • v i = (∑ i, ε i • v i) - ∑ i, c i • v i := by
    simp only [r, sub_smul, Finset.sum_sub_distrib, ss]
  have hx : ∑ i, r i • x i = 0 := by rw [hr]; exact sub_eq_zero.mpr (ht X).symm
  have hy : ∑ i, r i • (y i - A (x i)) = Y - A X := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, hx, map_zero, sub_zero]
    exact hr y
  have quad (i) :
      ‖x i‖ * r i ^ 2 = ‖x i‖ - s i * ⟪T X, x i⟫ - r i * ⟪T X, x i⟫ := by
    have h1 : s i ^ 2 = 1 := by
      rcases Int.units_eq_one_or (ε i) with hi | hi <;> norm_num [s, hi]
    have hc : c i * ‖x i‖ = ⟪T X, x i⟫ :=
      div_mul_cancel₀ _ (norm_pos_iff.mpr (hn i)).ne'
    unfold r
    rw [← hc]
    linear_combination ‖x i‖ * h1
  have hq : ∑ i, ‖x i‖ * r i ^ 2 = normSum x - ⟪X, T X⟫ := by
    have h1 : ⟪T X, ∑ i, s i • x i⟫ = ⟪X, T X⟫ := by rw [ss]; exact real_inner_comm _ _
    have h2 : ⟪T X, ∑ i, r i • x i⟫ = 0 := by rw [hx, inner_zero_right]
    simp only [inner_sum, real_inner_smul_right] at h1 h2
    simp only [quad, Finset.sum_sub_distrib, h1, h2, sub_zero, normSum]
  have h := weighted_cauchy hn (fun i => y i - A (x i)) r
  rwa [hy, hq] at h

end QubitSettings.Five.Frame
