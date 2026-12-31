import QubitMeasurements.Basic

/-!
# The five-setting parameter

We isolate the root in Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*, Theorem 1.1, equation (1.2).
-/

namespace QubitSettings.Five

/-- Maley's polynomial in the geometric parameter. -/
noncomputable def poly (x : ℝ) : ℝ :=
  4 * (1 - 2 * x) * (1 + 2 * x ^ 2) ^ 3 * (1 - x ^ 2) ^ 2 - (1 - 2 * x ^ 2)

private lemma exists_root : ∃ x ∈ Set.Ioo (45 / 100 : ℝ) (46 / 100), poly x = 0 := by
  have hc : Continuous poly := by unfold poly; fun_prop
  exact intermediate_value_Ioo' (show (45 / 100 : ℝ) ≤ 46 / 100 by norm_num) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (poly (46 / 100)) (poly (45 / 100)) by
      norm_num [Set.mem_Ioo, poly])

/-- The root selected by an exact rational bracket. -/
noncomputable def z : ℝ := Classical.choose exists_root

lemma z_bounds : 45 / 100 < z ∧ z < 46 / 100 :=
  (Classical.choose_spec exists_root).1

lemma z_root : poly z = 0 :=
  (Classical.choose_spec exists_root).2

-- In the coordinate t = (1 - 2x) / x the equation becomes Q(t) = 1024.
-- All nonconstant coefficients are positive.
private noncomputable def Q (t : ℝ) : ℝ :=
  1120 * t + (17344 * t ^ 2 + 43248 * t ^ 3 + 56256 * t ^ 4 + 46344 * t ^ 5
    + 26032 * t ^ 6 + 10244 * t ^ 7 + 2812 * t ^ 8 + 518 * t ^ 9
    + 58 * t ^ 10 + 3 * t ^ 11)

private lemma Q_strictMonoOn : StrictMonoOn Q (Set.Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  unfold Q
  exact add_lt_add_of_lt_of_le (by linarith) (by gcongr)

set_option maxHeartbeats 800000 in
private lemma Q_root {x : ℝ} (hx : 0 < x) (h : poly x = 0) :
    Q ((1 - 2 * x) / x) = 1024 := by
  have hid : poly x = x ^ 11 * (Q ((1 - 2 * x) / x) - 1024) := by
    unfold poly Q
    field_simp
    ring
  rw [hid] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

/-- The rational bracket selects the only root in the entire geometric interval. -/
lemma z_unique {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 2) (h : poly x = 0) : x = z := by
  have hz : 0 < z := by linarith [z_bounds.1]
  have h₁ : (1 - 2 * x) / x ∈ Set.Ici (0 : ℝ) :=
    div_nonneg (by linarith) hx.le
  have h₂ : (1 - 2 * z) / z ∈ Set.Ici (0 : ℝ) :=
    div_nonneg (by linarith [z_bounds.2]) hz.le
  have he := Q_strictMonoOn.injOn h₁ h₂ ((Q_root hx h).trans (Q_root hz z_root).symm)
  linarith [(div_eq_div_iff hx.ne' hz.ne').mp he]

end QubitSettings.Five
