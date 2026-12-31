import QubitMeasurements.Five.Extreme
import QubitMeasurements.Five.Rank

/-!
# An extreme optimizer with the same linear relations

For Amos J. Maley’s five-vector problem (*Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*, §§3, 5), we avoid classifying the
residual quadratic forms in §3 by selecting an extreme Gram matrix with the
original column lengths and relations. Both endpoints of a Gram midpoint
inherit its zero relations. Full rank gives the reverse linear factorization.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five.Orbit

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev Tuple := Fin 5 → E

private def fiber (x : Tuple) : Set Tuple :=
  {y | maxSignedSum y ≤ 1 ∧ (∀ i, ‖x i‖ = ‖y i‖) ∧
    ∀ r : LinearMap.ker (Fintype.linearCombination ℝ x), ∑ i, r.val i • y i = 0}

private lemma compact_fiber (x : Tuple) : IsCompact (fiber x) := by
  have hcap : IsClosed {y : Tuple | maxSignedSum y ≤ 1} := by
    simp_rw [maxSignedSum_le_iff]
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun ε => isClosed_le ?_ continuous_const
    refine continuous_norm.comp (continuous_finsetSum _ fun i _ => ?_)
    simp only [Units.smul_def]
    exact (continuous_apply i).zsmul _
  have hlen : IsClosed {y : Tuple | ∀ i, ‖x i‖ = ‖y i‖} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq continuous_const (continuous_apply i).norm
  have hrel : IsClosed {y : Tuple | ∀ r : LinearMap.ker (Fintype.linearCombination ℝ x),
      ∑ i, r.val i • y i = 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (r.val i)) continuous_const
  refine (isCompact_closedBall (0 : Tuple) 1).of_isClosed_subset
    (hcap.inter (hlen.inter hrel)) ?_
  intro y hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact norm_le_of_feasible (maxSignedSum_le_iff.mp hy.1)

/-- A zero quadratic form at the midpoint forces a zero at each endpoint. -/
private lemma midpoint_relations {y u v : Tuple}
    (hm : ∀ i j, ⟪u i, u j⟫ + ⟪v i, v j⟫ = 2 * ⟪y i, y j⟫)
    (r : Fin 5 → ℝ) (hr : ∑ i, r i • y i = 0) :
    (∑ i, r i • u i) = 0 ∧ (∑ i, r i • v i) = 0 := by
  have quad (w : Tuple) :
      ‖∑ i, r i • w i‖ ^ 2 = ∑ i, ∑ j, r i * r j * ⟪w i, w j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, real_inner_smul_left]
    ring
  have h : ‖∑ i, r i • u i‖ ^ 2 + ‖∑ i, r i • v i‖ ^ 2 = 2 * ‖∑ i, r i • y i‖ ^ 2 := by
    simp only [quad, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, hm]
    ring
  rw [hr, norm_zero] at h
  constructor <;> apply norm_eq_zero.mp <;> nlinarith

private lemma extreme_in_fiber {x y : Tuple} (hy : y ∈ fiber x)
    (hmax : ∀ w ∈ fiber x, gramEnergy w ≤ gramEnergy y) : ExtremeGram y := by
  intro u v hu hv hlu hlv hm i j
  have hu' := hmax u ⟨hu, fun k => (hy.2.1 k).trans (hlu k).symm,
    fun r => (midpoint_relations hm r.val (hy.2.2 r)).1⟩
  have hv' := hmax v ⟨hv, fun k => (hy.2.1 k).trans (hlv k).symm,
    fun r => (midpoint_relations hm r.val (hy.2.2 r)).2⟩
  exact eq_of_gramEnergy hu' hv' hm i j

private lemma factor_of_fiber {x y : Tuple} (hy : y ∈ fiber x)
    (hx : Submodule.span ℝ (Set.range x) = ⊤) (hy' : Submodule.span ℝ (Set.range y) = ⊤) :
    ∃ A : E →ₗ[ℝ] E, ∀ i, x i = A (y i) := by
  let X := Fintype.linearCombination ℝ x
  let Y := Fintype.linearCombination ℝ y
  have hrx : LinearMap.range X = ⊤ := (Fintype.range_linearCombination ℝ x).trans hx
  have hry : LinearMap.range Y = ⊤ := (Fintype.range_linearCombination ℝ y).trans hy'
  have hker : LinearMap.ker X = LinearMap.ker Y := by
    refine Submodule.eq_of_le_of_finrank_eq (fun r hr => hy.2.2 ⟨r, hr⟩) ?_
    have h₁ := X.finrank_range_add_finrank_ker
    have h₂ := Y.finrank_range_add_finrank_ker
    rw [hrx] at h₁
    rw [hry] at h₂
    exact Nat.add_left_cancel (h₁.trans h₂.symm)
  obtain ⟨B, hB⟩ := Y.exists_rightInverse_of_surjective hry
  have hb : Function.RightInverse B Y := LinearMap.ext_iff.mp hB
  refine ⟨X.comp B, fun i => ?_⟩
  have h : Pi.single i (1 : ℝ) - B (y i) ∈ LinearMap.ker X := by
    rw [hker, LinearMap.mem_ker, map_sub, hb (y i)]
    simp [Y]
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  simpa only [X, Fintype.linearCombination_apply_single, one_smul, LinearMap.comp_apply] using h

/-- Select an extreme maximizing Gram matrix with the prescribed lengths
and row space. The original tuple is a linear image of the selected one. -/
theorem select_extreme {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 5) (hsix : R 6 = 6 / √10) :
    ∃ y : Fin 5 → EuclideanSpace ℝ (Fin 3),
      maxSignedSum y ≤ 1 ∧ normSum y = R 5 ∧ ExtremeGram y ∧ (∀ i, ‖x i‖ = ‖y i‖) ∧
      ∃ A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ i, x i = A (y i) := by
  have hx : x ∈ fiber x := ⟨hf, fun _ => rfl, fun r => r.property⟩
  have he : ContinuousOn gramEnergy (fiber x) := by unfold gramEnergy; fun_prop
  obtain ⟨y, hy, hmax⟩ := (compact_fiber x).exists_isMaxOn ⟨x, hx⟩ he
  have hyl : normSum y = R 5 := by rw [← hl]; simp only [normSum, hy.2.1]
  exact ⟨y, hy.1, hyl, extreme_in_fiber hy (fun _ hw => hmax hw), hy.2.1,
    factor_of_fiber hy (full_span_of_optimal hsix hf hl) (full_span_of_optimal hsix hy.1 hyl)⟩

end QubitSettings.Five.Orbit
