import QubitMeasurements.Five.Family
import QubitMeasurements.Five.Root

/-!
# An exact lower bound for `R 5`

The normalized witness from Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*, Theorem 1.1 and §5.
The vector constant is the reciprocal of (1.3).
-/

namespace QubitSettings

namespace Five

noncomputable section

def u : ℝ := √(1 - z ^ 2)
def v : ℝ := 1 / (2 * u * (1 + 2 * z ^ 2))
def c : ℝ := z * u
def d : ℝ := z ^ 2
def e : ℝ := 1 - 2 * z ^ 2
def t : ℝ := c / (1 - 2 * v ^ 2)
def a : ℝ := t - c
def b : ℝ := √(t ^ 2 - c ^ 2)

/-- Candidate value of the vector constant. -/
def value : ℝ := (4 * v * t + 2 * z + e) / √(4 * t ^ 2 + e ^ 2)

lemma z_pos : 0 < z := by linarith [z_bounds.1]

lemma z_sq_lt : z ^ 2 < 1 / 4 := by
  nlinarith [z_pos, z_bounds.2]

lemma u_sq : u ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith [z_sq_lt])

lemma u_pos : 0 < u := Real.sqrt_pos.mpr (by linarith [z_sq_lt])

lemma v_pos : 0 < v := by
  have := u_pos
  unfold v
  positivity

lemma c_pos : 0 < c := mul_pos z_pos u_pos

lemma e_pos : 0 < e := by unfold e; linarith [z_sq_lt]

lemma denom_pos : 0 < 1 - 2 * v ^ 2 := by
  have hu : 5 / 6 < u := by nlinarith [u_sq, u_pos, z_sq_lt]
  have hv : v < 3 / 5 := by
    have := u_pos
    unfold v
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg this.le (sq_nonneg z)]
  nlinarith [v_pos]

lemma t_pos : 0 < t := div_pos c_pos denom_pos

lemma t_mul : t * (1 - 2 * v ^ 2) = c := div_mul_cancel₀ _ denom_pos.ne'

lemma a_pos : 0 < a := by
  have := mul_pos t_pos (pow_pos v_pos 2)
  unfold a
  linarith [t_mul]

lemma b_sq : b ^ 2 = t ^ 2 - c ^ 2 := by
  have h : c < t := sub_pos.mp a_pos
  exact Real.sq_sqrt (by nlinarith [c_pos])

lemma cap_pos : 0 < √(4 * t ^ 2 + e ^ 2) := by
  have := t_pos
  positivity

lemma exact_cap : maxSignedSum (family a b c d e) = √(4 * t ^ 2 + e ^ 2) := by
  have hb : b ^ 2 = a ^ 2 + 2 * a * c := by rw [b_sq]; unfold a; ring
  have hc : c ^ 2 = d ^ 2 + d * e := by
    unfold c d e
    rw [mul_pow, u_sq]
    ring
  rw [family_cap a_pos.le c_pos.le (show 0 ≤ d from sq_nonneg z) e_pos.le hb hc]
  unfold a
  rw [sub_add_cancel]

lemma exact_length : normSum (family a b c d e) = 4 * v * t + 2 * z + e := by
  have h₁ : a ^ 2 + b ^ 2 = (2 * v * t) ^ 2 := by
    unfold a
    rw [b_sq]
    linear_combination 2 * t * t_mul
  have h₂ : c ^ 2 + d ^ 2 = z ^ 2 := by
    unfold c d
    rw [mul_pow, u_sq]
    ring
  have hv := v_pos
  have ht := t_pos
  rw [family_length _ _ _ _ _ e_pos.le, h₁, h₂, Real.sqrt_sq (by positivity),
    Real.sqrt_sq z_pos.le]
  ring

/-- Rescale a tuple of known positive cap to unit cap. -/
lemma normalize {g : ℕ} {x : Fin g → EuclideanSpace ℝ (Fin 3)} {M : ℝ}
    (hM : 0 < M) (hc : maxSignedSum x = M) :
    maxSignedSum (fun i => M⁻¹ • x i) = 1 ∧
    normSum (fun i => M⁻¹ • x i) = normSum x / M := by
  have hs (ε : Fin g → ℤˣ) :
      ‖∑ i, ε i • M⁻¹ • x i‖ = ‖∑ i, ε i • x i‖ / M := by
    simp only [Units.smul_def, smul_comm (_ : ℤ) (M⁻¹), ← Finset.smul_sum,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM), div_eq_inv_mul]
  constructor
  · apply le_antisymm
    · refine maxSignedSum_le_iff.mpr fun ε => ?_
      rw [hs, div_le_iff₀ hM, one_mul]
      exact maxSignedSum_le_iff.mp hc.le ε
    · obtain ⟨ε, _, hε⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun ε : Fin g → ℤˣ => ‖∑ i, ε i • x i‖)
      have h := maxSignedSum_le_iff.mp (le_refl (maxSignedSum (fun i => M⁻¹ • x i))) ε
      have ht : ‖∑ i, ε i • x i‖ = M := hε.symm.trans hc
      rw [hs, ht, div_self hM.ne'] at h
      exact h
  · simp only [normSum, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),
      ← Finset.mul_sum, div_eq_inv_mul]

/-- The five vectors (1.4) divided by their common signed-sum cap. -/
def witness (i : Fin 5) : EuclideanSpace ℝ (Fin 3) :=
  (√(4 * t ^ 2 + e ^ 2))⁻¹ • family a b c d e i

theorem witness_spec : maxSignedSum witness = 1 ∧ normSum witness = value := by
  obtain ⟨hm, hl⟩ := normalize cap_pos exact_cap
  rw [exact_length] at hl
  exact ⟨hm, hl⟩

end
end Five

/-- Maley's exact five-vector configuration gives a lower bound on the supremum. -/
theorem fiveValue_le_R : Five.value ≤ R 5 :=
  (isGreatest_R 5).2 ⟨Five.witness, Five.witness_spec.1.le, Five.witness_spec.2⟩

end QubitSettings
