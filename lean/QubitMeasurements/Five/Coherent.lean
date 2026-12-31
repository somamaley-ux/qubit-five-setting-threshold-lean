import QubitMeasurements.Basic

/-!
# Excluding coherent normals

The rank obstruction in §5.2 of Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*. A zero coefficient in a nonnegative
dependence propagates along edges with negative inner product.
-/

namespace QubitSettings.Five

private lemma abs_dependence {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ 0) {c : Fin 5 → ℝ}
    (hc : ∑ i, c i • x i = 0) : ∑ i, |c i| • x i = 0 := by
  have hle : ‖∑ i, |c i| • x i‖ ^ 2 ≤ ‖∑ i, c i • x i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, ← mul_assoc, ← abs_mul]
    by_cases hij : i = j
    · subst j
      rw [abs_of_nonneg (mul_self_nonneg (c i))]
    · exact mul_le_mul_of_nonpos_right (le_abs_self _) (h i j hij)
  rw [hc, norm_zero, zero_pow (by decide)] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- A nonpositive off-diagonal Gram matrix with the negative edges connecting
every pair in at most two steps cannot occur for five vectors in three dimensions. -/
theorem no_coherent_frame (x : Fin 5 → EuclideanSpace ℝ (Fin 3))
    (h : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ 0)
    (hc : ∀ i j, i ≠ j → inner ℝ (x i) (x j) < 0 ∨
      ∃ k, inner ℝ (x i) (x k) < 0 ∧ inner ℝ (x k) (x j) < 0) : False := by
  have hdep : ¬ LinearIndependent ℝ (fun i : Fin 4 => x i.succ) := by
    intro hi
    have hf := hi.fintype_card_le_finrank
    simp at hf
  obtain ⟨b, hb, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let c : Fin 5 → ℝ := Fin.cons 0 b
  have hsum : ∑ i, c i • x i = 0 := by
    rw [Fin.sum_univ_succ]
    simp [c, hb]
  have ha := abs_dependence h hsum
  have step (i k : Fin 5) (hi : c i = 0) (hik : inner ℝ (x i) (x k) < 0) : c k = 0 := by
    have hd := congrArg (fun v => inner ℝ (x i) v) ha
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at hd
    have hn : ∀ l ∈ Finset.univ, |c l| * inner ℝ (x i) (x l) ≤ 0 := by
      intro l _
      by_cases hil : i = l
      · subst l
        simp [hi]
      · exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (h i l hil)
    have hk := (Finset.sum_eq_zero_iff_of_nonpos hn).mp hd k (Finset.mem_univ _)
    exact abs_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hik.ne)
  have hz : c 0 = 0 := by simp [c]
  have hne : c j.succ ≠ 0 := by simpa [c] using hj
  apply hne
  rcases hc 0 j.succ (Fin.succ_ne_zero j).symm with hneg | ⟨k, hk, hkj⟩
  · exact step _ _ hz hneg
  · exact step _ _ (step _ _ hz hk) hkj

end QubitSettings.Five
