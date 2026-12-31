import QubitMeasurements.Five.Geometry
import QubitMeasurements.Five.Stationary
import QubitMeasurements.Five.Witness

/-!
# Reduction of the five-setting value to a Gram matrix condition

Amos J. Maley, *Extremal Binary Qubit Measurements: Rigidity, Thresholds,
and Cut Certificates*, §§5.3–5.4. The existence of a maximizing tuple with the
specified Gram entries is a hypothesis of the final theorem in this file.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

/-- The off-diagonal pattern selected by the three triangular normals (5.1). -/
def ThreeNormals (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ α β δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < δ ∧
    ⟪x 0, x 1⟫ = -(α + β) ∧ ⟪x 0, x 2⟫ = β ∧ ⟪x 0, x 3⟫ = α ∧
    ⟪x 0, x 4⟫ = 0 ∧ ⟪x 1, x 2⟫ = β ∧ ⟪x 1, x 3⟫ = α ∧ ⟪x 1, x 4⟫ = 0 ∧
    ⟪x 2, x 3⟫ = δ ∧ ⟪x 2, x 4⟫ = δ ∧ ⟪x 3, x 4⟫ = -δ

private lemma pairValue_eq_twice {x y R m A B : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hs : x + y = R ^ 2) (hy : y = m ^ 2) (h : 2 * (A ^ 2 + B ^ 2) = R * (R - m)) :
    pairValue x y = 2 * √(A ^ 2 + B ^ 2) := by
  unfold pairValue
  rw [hs, hy, Real.sqrt_sq hm, Real.sqrt_sq hR]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (show 0 ≤ 2 * (R ^ 2 - m * R) by
    nlinarith [sq_nonneg A, sq_nonneg B]), mul_pow, Real.sq_sqrt (by positivity)]
  linarith

/-- Every interior point of the unit simplex has a realization by five vectors. -/
lemma objective_le_R {p q w : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w)
    (hs : p + q + w = 1) : objective p q w ≤ R 5 := by
  let m := √p
  let E := √q
  let K := √(w + p)
  let r := √(p + q)
  have hm : 0 < m := Real.sqrt_pos.mpr hp
  have he : 0 < E := Real.sqrt_pos.mpr hq
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have m2 : m ^ 2 = p := Real.sq_sqrt hp.le
  have e2 : E ^ 2 = q := Real.sq_sqrt hq.le
  have k2 : K ^ 2 = w + p := Real.sq_sqrt (by positivity)
  have r2 : r ^ 2 = p + q := Real.sq_sqrt (by positivity)
  have mk : m < K := (sq_lt_sq₀ hm.le hK.le).mp (by linarith)
  have er : E < r := (sq_lt_sq₀ he.le hr.le).mp (by linarith)
  let A := (K - m) / 2
  let B := √w / 2
  let C := m / 2
  let D := (r - E) / 2
  have hb : B ^ 2 = A ^ 2 + 2 * A * C := by
    unfold A B C
    rw [div_pow, Real.sq_sqrt hw.le]
    linarith
  have hc : C ^ 2 = D ^ 2 + D * E := by unfold C D; linarith
  refine (isGreatest_R 5).2 ⟨family A B C D E, ?_, ?_⟩
  · rw [family_cap (by unfold A; linarith) (by unfold C; positivity)
      (by unfold D; linarith) he.le hb hc]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by unfold A C; linarith⟩
  · have h₁ := pairValue_eq_twice (A := C) (B := D) hr.le he.le r2.symm e2.symm
      (by unfold C D; linarith)
    have h₂ := pairValue_eq_twice (A := A) (B := B) hK.le hm.le k2.symm m2.symm
      (by rw [hb]; unfold A C; ring)
    rw [family_length _ _ _ _ _ he.le, objective, h₁, h₂]
    unfold E
    ring

/-- A three-normal tuple is dominated by an interior point. -/
lemma dominates_of_threeNormals {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (h : maxSignedSum x ≤ 1) (hg : ThreeNormals x) :
    ∃ p q w : ℝ, 0 < p ∧ 0 < q ∧ 0 < w ∧ p + q + w = 1 ∧
      normSum x ≤ objective p q w := by
  obtain ⟨α, β, δ, ha, hb, hd, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hg
  obtain ⟨K, m, r, hm, hmk, he, hr, hr2, hc, h₁, h₂⟩ :=
    pair_bounds_of_gram ha hb hd h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have hs : ‖x 0 + x 1 + x 2 + x 3 + x 4‖ ≤ 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using maxSignedSum_le_iff.mp h 1
  have hcap : K ^ 2 + ‖x 4‖ ^ 2 ≤ 1 := by
    rw [← hc]
    simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hs
  let w := 1 - ‖x 4‖ ^ 2 - m ^ 2
  have hw : 0 < w := by unfold w; nlinarith
  have hK : K ≤ √(w + m ^ 2) := Real.le_sqrt_of_sq_le (by unfold w; linarith)
  have hu : ‖x 0‖ + ‖x 1‖ ≤ pairValue w (m ^ 2) := by
    unfold pairValue
    rw [Real.sqrt_sq hm.le]
    apply Real.le_sqrt_of_sq_le
    have hmul := mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hmk.le)
    have hmul' := mul_le_mul_of_nonneg_left (sub_le_sub_right hK m)
      (Real.sqrt_nonneg (w + m ^ 2))
    linarith only [h₁, hmul, hmul', Real.sq_sqrt (show 0 ≤ w + m ^ 2 by positivity)]
  have hv : ‖x 2‖ + ‖x 3‖ ≤ pairValue (m ^ 2) (‖x 4‖ ^ 2) := by
    unfold pairValue
    rw [← hr2, Real.sqrt_sq hr.le, Real.sqrt_sq he.le]
    exact Real.le_sqrt_of_sq_le (by linarith only [h₂])
  refine ⟨m ^ 2, ‖x 4‖ ^ 2, w, by positivity, by positivity, hw, by unfold w; ring, ?_⟩
  rw [objective, Real.sqrt_sq he.le]
  simp [normSum, Fin.sum_univ_succ]
  linarith only [hu, hv]

/-- It suffices to put one maximizing tuple in the three-normal form. -/
theorem R_five_of_threeNormals
    (h : ∃ x : Fin 5 → EuclideanSpace ℝ (Fin 3),
      maxSignedSum x ≤ 1 ∧ normSum x = R 5 ∧ ThreeNormals x) :
    R 5 = value := by
  obtain ⟨x, hx, hl, hg⟩ := h
  obtain ⟨p, q, w, hp, hq, hw, hs, hdom⟩ := dominates_of_threeNormals hx hg
  rw [hl] at hdom
  have hmax : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
      objective a b c ≤ objective p q w :=
    fun _ _ _ ha hb hc habc => (objective_le_R ha hb hc habc).trans hdom
  exact (le_antisymm hdom (objective_le_R hp hq hw hs)).trans
    (objective_eq_of_max hp hq hw hs hmax)

end QubitSettings.Five
