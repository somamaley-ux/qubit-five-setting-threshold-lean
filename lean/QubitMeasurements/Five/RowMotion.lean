import QubitMeasurements.Five.Extreme

/-!
# Motions within a fixed row space

A perturbation induced by a linear map on the ambient space can be tested
by midpoint extremality. Both signs of a sufficiently small perturbation of
the inner product are positive definite. Realize each new inner product
in orthonormal coordinates, keeping the ambient dimension equal to three.
-/

open Filter
open scoped RealInnerProductSpace Topology

namespace QubitSettings.Five

private abbrev Ambient := EuclideanSpace ℝ (Fin 3)

-- Work with an abstract vector space here so that the new norm is the only one in scope.
private lemma realize_form {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ F = 3) (B : InnerProductSpace.Core ℝ F) :
    ∃ T : F →ₗ[ℝ] Ambient, ∀ u v, ⟪T u, T v⟫ = B.inner u v := by
  let : NormedAddCommGroup F := @InnerProductSpace.Core.toNormedAddCommGroup ℝ F _ _ _ B
  let : InnerProductSpace ℝ F := InnerProductSpace.ofCore B.toCore
  let b := (stdOrthonormalBasis ℝ F).reindex (finCongr hdim)
  exact ⟨b.repr.toLinearEquiv.toLinearMap, fun u v => b.repr.inner_map_map u v⟩

private noncomputable def perturb (A : Ambient →ₗ[ℝ] Ambient) (t : ℝ) (u v : Ambient) : ℝ :=
  ⟪u, v⟫ + t * (⟪u, A v⟫ + ⟪v, A u⟫)

private lemma perturb_pos (A : Ambient →ₗ[ℝ] Ambient) {t : ℝ}
    (ht : |t| * (2 * ‖A.toContinuousLinearMap‖) < 1)
    {u : Ambient} (hu : u ≠ 0) : 0 < perturb A t u u := by
  have hb : |⟪u, A u⟫| ≤ ‖A.toContinuousLinearMap‖ * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖u‖ * ‖A u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A.toContinuousLinearMap‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm u) (norm_nonneg _)
      _ = _ := by ring
  have h : |t * (⟪u, A u⟫ + ⟪u, A u⟫)| < ‖u‖ ^ 2 := by
    rw [abs_mul, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ |t| * (2 * (‖A.toContinuousLinearMap‖ * ‖u‖ ^ 2)) := by gcongr
      _ = |t| * (2 * ‖A.toContinuousLinearMap‖) * ‖u‖ ^ 2 := by ring
      _ < 1 * ‖u‖ ^ 2 := mul_lt_mul_of_pos_right ht (pow_pos (norm_pos_iff.mpr hu) 2)
      _ = _ := one_mul _
  rw [perturb, real_inner_self_eq_norm_sq]
  linarith only [(abs_lt.mp h).1]

private lemma perturb_realization (A : Ambient →ₗ[ℝ] Ambient) {t : ℝ}
    (ht : |t| * (2 * ‖A.toContinuousLinearMap‖) < 1) :
    ∃ T : Ambient →ₗ[ℝ] Ambient, ∀ u v, ⟪T u, T v⟫ = perturb A t u v := by
  let B : InnerProductSpace.Core ℝ Ambient :=
    { inner := perturb A t
      conj_inner_symm := by
        intro u v
        simp only [perturb, starRingEnd_apply, star_trivial, real_inner_comm u v]
        ring
      re_inner_nonneg := by
        intro u
        change 0 ≤ perturb A t u u
        by_cases hu : u = 0
        · simp [hu, perturb]
        · exact (perturb_pos A ht hu).le
      add_left := by
        intro u v w
        simp only [perturb, map_add, inner_add_left, inner_add_right]
        ring
      smul_left := by
        intro u v r
        simp only [perturb, map_smul, real_inner_smul_left, real_inner_smul_right,
          starRingEnd_apply, star_trivial]
        ring
      definite := by
        intro u hu
        by_contra hn
        exact (perturb_pos A ht hn).ne' hu }
  exact realize_form finrank_euclideanSpace_fin B

private lemma small_caps {x : Fin 5 → Ambient} (hf : maxSignedSum x ≤ 1)
    (A : Ambient →ₗ[ℝ] Ambient)
    (hc : ∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
      ⟪∑ i, ε i • x i, A (∑ i, ε i • x i)⟫ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ ε : Fin 5 → ℤˣ,
      perturb A t (∑ i, ε i • x i) (∑ i, ε i • x i) ≤ 1 := by
  refine eventually_all.mpr fun ε => ?_
  let u := ∑ i, ε i • x i
  have h : ‖u‖ ≤ 1 := maxSignedSum_le_iff.mp hf ε
  rcases h.eq_or_lt with h | h
  · have hu : ⟪u, A u⟫ = 0 := hc ε h
    exact Eventually.of_forall fun t => by
      change perturb A t u u ≤ 1
      simp [perturb, hu, h]
  · have h₀ : perturb A 0 u u < 1 := by
      rw [perturb, real_inner_self_eq_norm_sq, zero_mul, add_zero]
      simpa using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr h
    have hcont : Continuous (fun t => perturb A t u u) := by unfold perturb; fun_prop
    exact ((hcont.tendsto 0).eventually_lt_const h₀).mono (fun _ hi => hi.le)

/-- For small parameters the perturbed Gram data are realized by feasible tuples
with the same column lengths. -/
private lemma small_tuples {x : Fin 5 → Ambient} (hf : maxSignedSum x ≤ 1)
    (A : Ambient →ₗ[ℝ] Ambient) (hd : ∀ i, ⟪x i, A (x i)⟫ = 0)
    (hc : ∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
      ⟪∑ i, ε i • x i, A (∑ i, ε i • x i)⟫ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ y : Fin 5 → Ambient, maxSignedSum y ≤ 1 ∧
      (∀ i, ‖y i‖ = ‖x i‖) ∧ ∀ i j, ⟪y i, y j⟫ = perturb A t (x i) (x j) := by
  have hp : ∀ᶠ t : ℝ in 𝓝 0, |t| * (2 * ‖A.toContinuousLinearMap‖) < 1 := by
    have h : Continuous (fun t : ℝ => |t| * (2 * ‖A.toContinuousLinearMap‖)) := by fun_prop
    exact (h.tendsto 0).eventually_lt_const (by simp)
  filter_upwards [hp, small_caps hf A hc] with t ht ht'
  obtain ⟨T, hT⟩ := perturb_realization A ht
  refine ⟨fun i => T (x i), maxSignedSum_le_iff.mpr ?_, ?_, fun i j => hT _ _⟩
  · intro ε
    apply le_of_sq_le_sq _ zero_le_one
    rw [← real_inner_self_eq_norm_sq, one_pow]
    have hs : ∑ i, ε i • T (x i) = T (∑ i, ε i • x i) := by
      simp only [map_sum, map_zsmul_unit]
    rw [hs, hT]
    exact ht' ε
  · intro i
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, hT, perturb, hd i, real_inner_self_eq_norm_sq]
    ring

/-- At an extreme feasible Gram matrix, any motion induced by a linear map
preserving column lengths and contact lengths to first order has zero Gram derivative. -/
theorem row_motion {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} (he : ExtremeGram x)
    (hf : maxSignedSum x ≤ 1)
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hd : ∀ i, ⟪x i, A (x i)⟫ = 0)
    (hc : ∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
      ⟪∑ i, ε i • x i, A (∑ i, ε i • x i)⟫ = 0) :
    ∀ i j, ⟪x i, A (x j)⟫ + ⟪x j, A (x i)⟫ = 0 := by
  have hp := small_tuples hf A hd hc
  have hn := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hp
  obtain ⟨t, ht, ⟨y, hy, hy', hy''⟩, ⟨z, hz, hz', hz''⟩⟩ := (hp.and hn).exists_gt
  have hmid (i j) : ⟪y i, y j⟫ + ⟪z i, z j⟫ = 2 * ⟪x i, x j⟫ := by
    rw [hy'', hz'']
    unfold perturb
    ring
  intro i j
  have h := he y z hy hz hy' hz' hmid i j
  rw [hy'', hz''] at h
  unfold perturb at h
  exact (mul_eq_zero.mp (show t * (⟪x i, A (x j)⟫ + ⟪x j, A (x i)⟫) = 0 by
    linarith only [h])).resolve_left ht.ne'

end QubitSettings.Five
