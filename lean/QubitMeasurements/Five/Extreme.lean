import QubitMeasurements.Five.Exclusion

/-!
# Choosing an extremal maximizer

For the value problem in §3 of Maley, choose a single maximizer with maximal
sum of squared Gram entries. At fixed diagonal its Gram matrix cannot be
the midpoint of two distinct feasible Gram matrices.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

private abbrev Tuple := Fin 5 → EuclideanSpace ℝ (Fin 3)

/-- Squared Frobenius norm of the Gram matrix. -/
noncomputable def gramEnergy (x : Tuple) : ℝ :=
  ∑ i, ∑ j, ⟪x i, x j⟫ ^ 2

/-- Midpoint extremality among feasible Gram matrices with the given diagonal. -/
def ExtremeGram (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ y z : Fin 5 → EuclideanSpace ℝ (Fin 3), maxSignedSum y ≤ 1 → maxSignedSum z ≤ 1 →
    (∀ i, ‖y i‖ = ‖x i‖) → (∀ i, ‖z i‖ = ‖x i‖) →
    (∀ i j, ⟪y i, y j⟫ + ⟪z i, z j⟫ = 2 * ⟪x i, x j⟫) →
    ∀ i j, ⟪y i, y j⟫ = ⟪z i, z j⟫

/-- Strict convexity of the squared norm at a Gram midpoint. -/
lemma eq_of_gramEnergy {x y z : Tuple} (h₁ : gramEnergy y ≤ gramEnergy x)
    (h₂ : gramEnergy z ≤ gramEnergy x)
    (hmid : ∀ i j, ⟪y i, y j⟫ + ⟪z i, z j⟫ = 2 * ⟪x i, x j⟫) :
    ∀ i j, ⟪y i, y j⟫ = ⟪z i, z j⟫ := by
  intro i j
  have hid : (∑ k, ∑ l, (⟪y k, y l⟫ - ⟪z k, z l⟫) ^ 2) =
      2 * gramEnergy y + 2 * gramEnergy z - 4 * gramEnergy x := by
    simp only [gramEnergy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hs := congrArg (fun a : ℝ => a ^ 2) (hmid k l)
    linarith only [hs]
  have hs : (⟪y i, y j⟫ - ⟪z i, z j⟫) ^ 2 ≤
      ∑ k, ∑ l, (⟪y k, y l⟫ - ⟪z k, z l⟫) ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
      ∑ l, (⟪y k, y l⟫ - ⟪z k, z l⟫) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun l => (⟪y i, y l⟫ - ⟪z i, z l⟫) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

private lemma extreme_of_energy {x : Tuple} (hx : normSum x = R 5)
    (he : ∀ y : Tuple, maxSignedSum y ≤ 1 → normSum y = R 5 → gramEnergy y ≤ gramEnergy x) :
    ExtremeGram x := by
  intro y z hy hz hyl hzl hmid i j
  have h₁ := he y hy (by rw [← hx]; simp only [normSum, hyl])
  have h₂ := he z hz (by rw [← hx]; simp only [normSum, hzl])
  exact eq_of_gramEnergy h₁ h₂ hmid i j

lemma cap_of_optimal {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1)
    (hl : normSum x = R 5) : maxSignedSum x = 1 := by
  have h₀ : 0 ≤ R 5 := by rw [← hl]; unfold normSum; positivity
  have hpos : 0 < R 5 := by nlinarith [strict_comparison]
  have h : R 5 ≤ 5 * maxSignedSum x := by
    rw [← hl]
    simpa [normSum] using Finset.sum_le_sum (s := Finset.univ)
      (fun (i : Fin 5) _ => norm_le_of_feasible (maxSignedSum_le_iff.mp (le_refl (maxSignedSum x))) i)
  have hM : 0 < maxSignedSum x := by linarith
  obtain ⟨hm, hn⟩ := normalize hM rfl
  have hle : normSum x / maxSignedSum x ≤ R 5 := (isGreatest_R 5).2 ⟨_, hm.le, hn⟩
  rw [div_le_iff₀ hM, hl] at hle
  exact le_antisymm hc ((mul_le_mul_iff_right₀ hpos).mp (by simpa using hle))

/-- Among optimizers choose one whose Gram matrix cannot split at fixed lengths. -/
theorem exists_extreme :
    ∃ x : Fin 5 → EuclideanSpace ℝ (Fin 3),
      maxSignedSum x = 1 ∧ normSum x = R 5 ∧ ExtremeGram x := by
  let K : Set Tuple := {x | maxSignedSum x ≤ 1 ∧ normSum x = R 5}
  have hcap : IsClosed {x : Tuple | maxSignedSum x ≤ 1} := by
    simp_rw [maxSignedSum_le_iff]
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun ε => isClosed_le ?_ continuous_const
    refine continuous_norm.comp (continuous_finsetSum _ fun i _ => ?_)
    simp only [Units.smul_def]
    exact (continuous_apply i).zsmul _
  have hl : Continuous (fun x : Tuple => normSum x) := by unfold normSum; fun_prop
  have hcl : IsClosed K := hcap.inter (isClosed_eq hl continuous_const)
  have hsub : K ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact norm_le_of_feasible (maxSignedSum_le_iff.mp hx.1)
  have hc : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
  have hn : K.Nonempty := (isGreatest_R 5).1
  have he : ContinuousOn gramEnergy K := by unfold gramEnergy; fun_prop
  obtain ⟨x, ⟨hx, hxl⟩, hmax⟩ := hc.exists_isMaxOn hn he
  exact ⟨x, cap_of_optimal hx hxl, hxl, extreme_of_energy hxl (fun _ h₁ h₂ => hmax ⟨h₁, h₂⟩)⟩

end QubitSettings.Five
