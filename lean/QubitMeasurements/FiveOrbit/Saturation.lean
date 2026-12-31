import QubitMeasurements.FiveOrbit.Parameters

/-!
# Simultaneous equality in the two pair estimates

Maley, §§5.3–5.4. Keep the parameters of the original tuple while
comparing it with a symmetric tuple on the simplex. Increasing the
available first-pair radius would strictly improve its bound.
-/

namespace QubitSettings.Five.Orbit

private lemma bound_sq {x y t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hst : s < t)
    (hxy : x + y = t ^ 2) (hy : y = s ^ 2) :
    pairValue x y ^ 2 = 2 * t * (t - s) := by
  have h : 0 ≤ 2 * t * (t - s) := by have := sub_pos.mpr hst; positivity
  unfold pairValue
  rw [hxy, hy, Real.sqrt_sq ht.le, Real.sqrt_sq hs.le,
    show 2 * (t ^ 2 - s * t) = 2 * t * (t - s) by ring, Real.sq_sqrt h]

/-- Equality of the objective forces saturation of all three inequalities.
No assumption on the active signs of the original tuple is needed. -/
lemma saturation {K m r E L J : ℝ} (hm : 0 < m) (hmK : m < K)
    (he : 0 < E) (hr : 0 < r) (hrm : r ^ 2 = m ^ 2 + E ^ 2)
    (hcap : K ^ 2 + E ^ 2 ≤ 1)
    (hL : L ^ 2 ≤ 2 * K * (K - m)) (hJ : J ^ 2 ≤ 2 * r * (r - E))
    (hopt : L + J + E = R 5) :
    K ^ 2 + E ^ 2 = 1 ∧ L ^ 2 = 2 * K * (K - m) ∧ J ^ 2 = 2 * r * (r - E) ∧
      R 5 ≤ objective (m ^ 2) (E ^ 2) (K ^ 2 - m ^ 2) := by
  let w := 1 - E ^ 2 - m ^ 2
  let B := √(w + m ^ 2)
  have hw : 0 < w := by unfold w; nlinarith
  have hB : 0 < B := by unfold B; positivity
  have hB₂ : w + m ^ 2 = B ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hKB : K ≤ B := Real.le_sqrt_of_sq_le (by unfold w; linarith)
  have hrE : E < r := (sq_lt_sq₀ he.le hr.le).mp (by nlinarith)
  have hleft := bound_sq hB hm (hmK.trans_le hKB) hB₂ rfl
  have hright := bound_sq hr he hrE hrm.symm (rfl : E ^ 2 = E ^ 2)
  have hmono : 2 * K * (K - m) ≤ 2 * B * (B - m) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hKB) (by linarith : 0 ≤ B + K - m)]
  have hl : L ≤ pairValue w (m ^ 2) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [hleft]
    exact hL.trans hmono
  have hj : J ≤ pairValue (m ^ 2) (E ^ 2) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [hright]
    exact hJ
  have upper := objective_le_R (sq_pos_of_pos hm) (sq_pos_of_pos he) hw
    (by unfold w; ring)
  rw [objective, Real.sqrt_sq he.le] at upper
  have el : L = pairValue w (m ^ 2) := by linarith only [hopt, hl, hj, upper]
  have ej : J = pairValue (m ^ 2) (E ^ 2) := by linarith only [hopt, hl, hj, upper]
  rw [← el] at hleft
  rw [← ej] at hright
  have eq : K = B := by
    by_contra h
    have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne hKB h)) (by linarith : 0 < B + K - m)
    linarith only [hpos, hL, hleft]
  rw [← eq] at hleft hB₂
  refine ⟨by unfold w at hB₂; linarith, hleft, hright, ?_⟩
  rw [show K ^ 2 - m ^ 2 = w by linarith only [hB₂], objective, Real.sqrt_sq he.le]
  linarith only [hopt, el, ej]

end QubitSettings.Five.Orbit
