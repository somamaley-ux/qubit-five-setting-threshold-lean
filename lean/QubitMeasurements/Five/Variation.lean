import QubitMeasurements.Basic

/-!
# A second-order test at a maximizer

The perturbation argument in Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*, §3.2. Here the acceleration is twice the
paper's quadratic coefficient. Rationalizing each norm difference gives the
second variation from continuity alone.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace QubitSettings.Five

private abbrev V := EuclideanSpace ℝ (Fin 3)

private noncomputable def columnPath (x y z : V) (t : ℝ) : V :=
  x + t • y + (t ^ 2 / 2) • z

private noncomputable def remainderSq (x y z : V) (t : ℝ) : ℝ :=
  ‖y‖ ^ 2 + ⟪x, z⟫ + t * ⟪y, z⟫ + t ^ 2 / 4 * ‖z‖ ^ 2

private lemma columnPath_sq (x y z : V) (t : ℝ) :
    ‖columnPath x y z t‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y⟫ + t ^ 2 * remainderSq x y z t := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [columnPath, remainderSq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, real_inner_comm x y, real_inner_comm x z,
    real_inner_comm y z]
  ring

private lemma cap_eventually (x y z : V) (hf : ‖x‖ ≤ 1)
    (hc : ‖x‖ = 1 → ⟪x, y⟫ ≤ 0) (hs : ‖x‖ = 1 → ‖y‖ ^ 2 + ⟪x, z⟫ < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖columnPath x y z t‖ ≤ 1 := by
  rcases hf.lt_or_eq with h | h
  · have hp : Continuous (fun t => ‖columnPath x y z t‖) := by unfold columnPath; fun_prop
    have h₀ : ‖columnPath x y z 0‖ < 1 := by simpa [columnPath] using h
    exact ((hp.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const h₀
  · have hr : Continuous (remainderSq x y z) := by unfold remainderSq; fun_prop
    have h₀ : remainderSq x y z 0 < 0 := by simpa [remainderSq] using hs h
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), remainderSq x y z t ≤ 0 :=
      ((hr.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const h₀
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht₀
    change 0 < t at ht₀
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [columnPath_sq, h]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * t by positivity) (hc h),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) ht]

private lemma columnPath_sum (x y z : Fin 5 → V) (t : ℝ) (ε : Fin 5 → ℤˣ) :
    ∑ i, ε i • columnPath (x i) (y i) (z i) t =
      columnPath (∑ i, ε i • x i) (∑ i, ε i • y i) (∑ i, ε i • z i) t := by
  simp only [columnPath, Units.smul_def, smul_add, smul_comm (_ : ℤ) (_ : ℝ),
    Finset.sum_add_distrib, ← Finset.smul_sum]

private noncomputable def lengthTerm (x y z : V) (t : ℝ) : ℝ :=
  2 * remainderSq x y z t / (‖columnPath x y z t‖ + ‖x‖)

private lemma length_identity {x y : V} (z : V) (hx : x ≠ 0) (hd : ⟪x, y⟫ = 0) (t : ℝ) :
    t ^ 2 * lengthTerm x y z t = 2 * (‖columnPath x y z t‖ - ‖x‖) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold lengthTerm
  rw [← mul_div_assoc]
  apply (div_eq_iff (by positivity)).mpr
  have h := columnPath_sq x y z t
  rw [hd] at h
  linear_combination -2 * h

private lemma length_limit {x : V} (hx : x ≠ 0) (y z : V) :
    Tendsto (lengthTerm x y z) (𝓝[>] (0 : ℝ)) (𝓝 ((‖y‖ ^ 2 + ⟪x, z⟫) / ‖x‖)) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h : Continuous (lengthTerm x y z) := by
    unfold lengthTerm remainderSq columnPath
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)
  have h₀ : lengthTerm x y z 0 = (‖y‖ ^ 2 + ⟪x, z⟫) / ‖x‖ := by
    simp [lengthTerm, remainderSq, columnPath, ← two_mul]
    field_simp
  rw [← h₀]
  exact (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A perturbation preserving all column lengths to first order, nonincreasing
at all contacts to first order and strictly decreasing there to second order,
cannot increase the length sum to second order. -/
theorem variation {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 5) (hn : ∀ i, x i ≠ 0)
    (y z : Fin 5 → EuclideanSpace ℝ (Fin 3)) (hd : ∀ i, ⟪x i, y i⟫ = 0)
    (hc : ∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
      ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ ≤ 0)
    (hs : ∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
      ‖∑ i, ε i • y i‖ ^ 2 + ⟪∑ i, ε i • x i, ∑ i, ε i • z i⟫ < 0) :
    (∑ i, (‖y i‖ ^ 2 + ⟪x i, z i⟫) / ‖x i‖) ≤ 0 := by
  have hcap : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Fin 5 → ℤˣ,
      ‖∑ i, ε i • columnPath (x i) (y i) (z i) t‖ ≤ 1 := by
    apply eventually_all.mpr
    intro ε
    simp only [columnPath_sum]
    exact cap_eventually _ _ _ (maxSignedSum_le_iff.mp hf ε) (hc ε) (hs ε)
  refine le_of_tendsto (tendsto_finsetSum Finset.univ
    (fun i _ => length_limit (hn i) (y i) (z i))) ?_
  filter_upwards [hcap, self_mem_nhdsWithin] with t ht ht₀
  change 0 < t at ht₀
  let v := fun i => columnPath (x i) (y i) (z i) t
  have hle : normSum v ≤ normSum x := by
    rw [hl]
    exact (isGreatest_R 5).2 ⟨v, maxSignedSum_le_iff.mpr ht, rfl⟩
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos ht₀)
  calc
    _ = 2 * (normSum v - normSum x) := by
      rw [Finset.mul_sum, normSum, normSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => length_identity (z i) (hn i) (hd i) t
    _ ≤ 0 := by linarith

end QubitSettings.Five
