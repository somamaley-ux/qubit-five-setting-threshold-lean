import QubitMeasurements.Five.Transport

/-!
# Reading off the Gram coefficients

The coefficient comparison in (5.4) of Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates*.
A mixed difference at the all-plus vertex isolates each off-diagonal entry.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

private def flip (i : Fin 5) (ε : Fin 5 → ℤˣ) (k : Fin 5) : ℤˣ :=
  if k = i then -ε k else ε k

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma flip_sum (x : Fin 5 → E) (ε : Fin 5 → ℤˣ) (i : Fin 5) :
    (∑ k, flip i ε k • x k) = (∑ k, ε k • x k) - (ε i • x i + ε i • x i) := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, eq_comm]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [flip, Units.smul_def]
  · intro j _ h
    simp [flip, h]
  · simp

private lemma mixed (x : Fin 5 → E) {i j : Fin 5} (hij : i ≠ j) :
    ‖∑ k, (1 : Fin 5 → ℤˣ) k • x k‖ ^ 2 -
      ‖∑ k, flip i 1 k • x k‖ ^ 2 -
      ‖∑ k, flip j 1 k • x k‖ ^ 2 +
      ‖∑ k, flip i (flip j 1) k • x k‖ ^ 2 = 8 * ⟪x i, x j⟫ := by
  rw [flip_sum x 1 i, flip_sum x 1 j, flip_sum x (flip j 1) i, flip_sum x 1 j]
  have h : flip j 1 i = 1 := by simp [flip, hij]
  simp only [h, Pi.one_apply, one_smul, norm_sub_sq_real, inner_sub_left, inner_add_right,
    inner_add_left, real_inner_comm (x i) (x j)]
  ring

/-- A decomposition of the cap deficit by three normals gives their
off-diagonal Gram representation, without any independence assumption. -/
lemma gram_of_slacks {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} {A B C : Fin 5 → ℤ}
    {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (h : ∀ ε : Fin 5 → ℤˣ, 1 - ‖∑ i, ε i • x i‖ ^ 2 =
      α * (‖∑ i, ε i • (A i : ℝ)‖ ^ 2 - 1) +
      β * (‖∑ i, ε i • (B i : ℝ)‖ ^ 2 - 1) +
      δ * (‖∑ i, ε i • (C i : ℝ)‖ ^ 2 - 1)) :
    GramRows x A B C := by
  refine ⟨α, β, δ, hα, hβ, hδ, fun i j hij => ?_⟩
  have hA := mixed (fun k => (A k : ℝ)) hij
  have hB := mixed (fun k => (B k : ℝ)) hij
  have hC := mixed (fun k => (C k : ℝ)) hij
  simp only [Real.inner_apply] at hA hB hC
  linear_combination -(h 1 - h (flip i 1) - h (flip j 1) + h (flip i (flip j 1))
    + mixed x hij + α * hA + β * hB + δ * hC) / 8

/-- A nonorthogonal pair prevents the entire deficit from vanishing. -/
lemma deficit_ne_zero {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} {i j : Fin 5}
    (hij : i ≠ j) (h : ⟪x i, x j⟫ ≠ 0) :
    (fun ε : Fin 5 → ℤˣ => 1 - ‖∑ k, ε k • x k‖ ^ 2) ≠ 0 := by
  intro hz
  have he (ε : Fin 5 → ℤˣ) : 1 - ‖∑ k, ε k • x k‖ ^ 2 = 0 := congrFun hz ε
  apply h
  linear_combination -(he 1 - he (flip i 1) - he (flip j 1) + he (flip i (flip j 1))
    + mixed x hij) / 8

end QubitSettings.Five
