import QubitMeasurements.Five.Witness

/-!
# A strict five-setting comparison and a reduction to four columns

Amos J. Maley, *Extremal Binary Qubit Measurements: Rigidity, Thresholds, and
Cut Certificates*, §5.1. The simple comparison tuple suffices to rule out
degenerate pairs once the four-setting value is known.
-/

namespace QubitSettings.Five

/-- Maley's strict comparison with the isolated-axis bound. -/
theorem strict_comparison : 17 / 5 < R 5 ^ 2 := by
  let x := family (1 / 2) (√5 / 2) 1 (1 / 2) (3 / 2)
  have hcap : maxSignedSum x = √(45 / 4) := by
    have hb : (√5 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) * 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    unfold x
    rw [family_cap (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb (by norm_num)]
    norm_num
  have hl : 1237 / 200 < normSum x := by
    have h₁ : 2449 / 2000 < √((1 / 2) ^ 2 + (√5 / 2) ^ 2) := by
      apply Real.lt_sqrt_of_sq_lt
      rw [div_pow (√5), Real.sq_sqrt (by norm_num)]
      norm_num
    have h₂ : 1118 / 1000 < √(1 ^ 2 + (1 / 2) ^ 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
    unfold x
    rw [family_length _ _ _ _ _ (by norm_num)]
    linarith
  obtain ⟨hm, hn⟩ := normalize (by positivity) hcap
  have h : normSum x / √(45 / 4) ≤ R 5 := (isGreatest_R 5).2 ⟨_, hm.le, hn⟩
  have hlt : (1237 / 200) / √(45 / 4) < R 5 :=
    (div_lt_div_of_pos_right hl (by positivity)).trans_le h
  refine lt_trans ?_ ((sq_lt_sq₀ (by positivity) (le_trans (by positivity) hlt.le)).mpr hlt)
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- A pair aligned by a sign switch can be merged without changing the
length sum, and every signed sum after merging is an original signed sum. -/
lemma merge_le_R_four {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hx : maxSignedSum x ≤ 1) {i j : Fin 5} (hij : i ≠ j) (σ : ℤˣ)
    (hσ : ‖σ • x i + x j‖ = ‖x i‖ + ‖x j‖) : normSum x ≤ R 4 := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  let y := fun l : Fin 4 => (if l = k then σ • x i else 0) + x (i.succAbove l)
  refine (isGreatest_R 4).2 ⟨y, maxSignedSum_le_iff.mpr ?_, ?_⟩
  · intro ε
    have h := maxSignedSum_le_iff.mp hx (i.insertNth (ε k * σ) ε)
    rw [Fin.sum_univ_succAbove _ i] at h
    simpa [y, smul_add, smul_ite_zero, Finset.sum_add_distrib, mul_smul] using h
  · have hy (l : Fin 4) :
        ‖y l‖ = (if l = k then ‖x i‖ else 0) + ‖x (i.succAbove l)‖ := by
      by_cases h : l = k
      · subst l
        simpa [y, hk] using hσ
      · simp [y, h]
    unfold normSum
    rw [Fin.sum_univ_succAbove _ i]
    simp [hy, Finset.sum_add_distrib]

/-- Any pair of proportional columns reduces the objective to at most `R 4`. -/
lemma parallel_le_R_four {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hx : maxSignedSum x ≤ 1) {i j : Fin 5} (hij : i ≠ j) {r : ℝ}
    (h : x i = r • x j) : normSum x ≤ R 4 := by
  have hs (s : ℝ) : s • x j + x j = (s + 1) • x j := by rw [add_smul, one_smul]
  rcases le_total 0 r with hr | hr
  · apply merge_le_R_four hx hij 1
    rw [one_smul, h, hs, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r + 1), abs_of_nonneg hr]
    ring
  · apply merge_le_R_four hx hij (-1)
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
    rw [h, ← neg_smul, hs, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ -r + 1), abs_of_nonpos hr]
    ring

/-- The four-setting value and the strict comparison exclude proportional
columns of any maximizing quintuple. -/
lemma not_parallel_of_optimal (hfour : R 4 = √13 / 2)
    {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hx : maxSignedSum x ≤ 1)
    (hmax : normSum x = R 5) {i j : Fin 5} (hij : i ≠ j) (r : ℝ) : x i ≠ r • x j := by
  intro h
  have hle := parallel_le_R_four hx hij h
  rw [hmax, hfour] at hle
  have hpos : 0 ≤ R 5 := by rw [← hmax]; unfold normSum; positivity
  have hsq := (sq_le_sq₀ hpos (by positivity)).mpr hle
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith [strict_comparison]

lemma ne_zero_of_optimal (hfour : R 4 = √13 / 2)
    {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hx : maxSignedSum x ≤ 1)
    (hmax : normSum x = R 5) (i : Fin 5) : x i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  simpa using not_parallel_of_optimal hfour hx hmax hj.symm 0

end QubitSettings.Five
