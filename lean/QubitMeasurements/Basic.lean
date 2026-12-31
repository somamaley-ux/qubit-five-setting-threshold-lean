import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# The constant `R_g`

For `x = (x₁, …, x_g) ∈ (ℝ³)^g` put `L(x) = ∑ᵢ ‖xᵢ‖` and `M(x) = max_{ε ∈ {±1}^g} ‖∑ᵢ εᵢ xᵢ‖`.  This
file defines `R_g = max {L(x) : M(x) ≤ 1}` and proves that the maximum is attained.
-/

namespace QubitSettings

/-- The length sum `L(x) = ∑ᵢ ‖xᵢ‖` of a `g`-tuple of vectors in `ℝ³`. -/
noncomputable def normSum {g : ℕ} (x : Fin g → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ‖x i‖

/-- The largest signed sum `M(x) = max_{ε ∈ {±1}^g} ‖∑ᵢ εᵢ xᵢ‖`. -/
noncomputable def maxSignedSum {g : ℕ} (x : Fin g → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ε : Fin g → ℤˣ => ‖∑ i, ε i • x i‖

/-- `R_g = max {L(x) : x ∈ (ℝ³)^g, M(x) ≤ 1}`; the maximum is attained by `isGreatest_R`. -/
noncomputable def R (g : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin g → EuclideanSpace ℝ (Fin 3), maxSignedSum x ≤ 1 ∧ normSum x = r}

lemma maxSignedSum_le_iff {g : ℕ} {x : Fin g → EuclideanSpace ℝ (Fin 3)} {b : ℝ} :
    maxSignedSum x ≤ b ↔ ∀ ε : Fin g → ℤˣ, ‖∑ i, ε i • x i‖ ≤ b := by
  simp [maxSignedSum]

lemma norm_le_of_feasible {g : ℕ} {x : Fin g → EuclideanSpace ℝ (Fin 3)} {b : ℝ}
    (h : ∀ ε : Fin g → ℤˣ, ‖∑ i, ε i • x i‖ ≤ b) (i : Fin g) : ‖x i‖ ≤ b := by
  have key : (2 : ℝ) • x i = ∑ j, (1 : Fin g → ℤˣ) j • x j
      - ∑ j, (Function.update (1 : Fin g → ℤˣ) i (-1)) j • x j := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [Units.smul_def, two_smul]
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  have h2 : ‖(2 : ℝ) • x i‖ ≤ b + b := by
    rw [key]
    exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))
  rw [norm_smul] at h2
  norm_num at h2
  linarith

/-- The supremum defining `R g` is a maximum, for every `g`. -/
theorem isGreatest_R (g : ℕ) :
    IsGreatest
      {r : ℝ | ∃ x : Fin g → EuclideanSpace ℝ (Fin 3), maxSignedSum x ≤ 1 ∧ normSum x = r}
      (R g) := by
  set K : Set (Fin g → EuclideanSpace ℝ (Fin 3)) := {x | ∀ ε : Fin g → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1}
    with hK
  have hclosed : IsClosed K := by
    rw [hK, Set.ofPred_forall]
    refine isClosed_iInter fun ε => isClosed_le ?_ continuous_const
    refine continuous_norm.comp (continuous_finsetSum _ fun i _ => ?_)
    simp only [Units.smul_def]
    exact (continuous_apply i).zsmul _
  have hsub : K ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact norm_le_of_feasible hx
  have hcomp : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := ⟨0, fun ε => by simp⟩
  have hcont : ContinuousOn (fun x : Fin g → EuclideanSpace ℝ (Fin 3) => normSum x) K := by
    unfold normSum
    fun_prop
  obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  have hG : IsGreatest {r : ℝ | ∃ x : Fin g → EuclideanSpace ℝ (Fin 3),
      maxSignedSum x ≤ 1 ∧ normSum x = r} (normSum x) := by
    refine ⟨⟨x, maxSignedSum_le_iff.2 hx, rfl⟩, ?_⟩
    rintro r ⟨y, hy, rfl⟩
    exact hmax (maxSignedSum_le_iff.1 hy)
  have hR : R g = normSum x := hG.csSup_eq
  rw [hR]
  exact hG

end QubitSettings
