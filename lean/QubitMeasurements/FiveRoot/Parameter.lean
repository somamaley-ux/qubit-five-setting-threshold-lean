import QubitMeasurements.Five.Witness

/-!
# The squared vector value in the parameter field

Use the bracketed parameter from Maley, Theorem 1.1. Clear the
denominators before reducing by the parameter polynomial.
-/

noncomputable section
namespace QubitSettings.FiveRoot
open Five

def squareValue (x : ℝ) :=
  -4*x^9 + 2*x^8 + 5*x^5 - 5*x^4/2 - 4*x^3 + 3*x^2 - x + 29/8

private def den (x : ℝ) := 2 * (1-x^2) * (1+2*x^2)^2 - 1

private lemma reciprocal : 2*u*(1+2*z^2)*v = 1 := by
  have := u_pos
  unfold v
  field_simp

private lemma denominator :
    den z = (2 * u^2 * (1+2*z^2)^2) * (1-2*v^2) := by
  unfold den
  rw [← u_sq]
  linear_combination (2*u*(1+2*z^2)*v + 1)*reciprocal

private lemma den_add : den z + 1 = 2 * u^2 * (1+2*z^2)^2 := by simp [den,u_sq]

private lemma scaled_t : t * den z = z * u * (den z + 1) := by
  rw [den_add,denominator,mul_left_comm, t_mul,c,mul_comm]

set_option maxHeartbeats 1200000 in
private lemma reduce (x : ℝ) (hx : poly x = 0) :
    (4*x*(1-x^2)*(1+2*x^2)+(2*x+(1-2*x^2))*den x)^2 =
      squareValue x * (4*x^2*(1-x^2)*(den x+1)^2 + (1-2*x^2)^2 * den x^2) := by
  unfold poly at hx
  unfold squareValue den
  linear_combination
    (-4*x^10 - 6*x^8 + 7*x^6 - 4*x^5 + 15*x^4/2 + 2*x^3 - 19*x^2/4 + 2*x - 7/8) * hx

theorem square_value : value ^ 2 = squareValue z := by
  have hd : 0 < den z := by
    rw [denominator]
    have := u_pos
    exact mul_pos (by positivity) denom_pos
  have h₁ : (4*v*t + 2*z + e) * den z =
      4*z*(1-z^2)*(1+2*z^2)+(2*z+(1-2*z^2))*den z := by
    rw [add_assoc, add_mul, mul_assoc (4*v), scaled_t, den_add, ← u_sq]
    unfold e
    linear_combination 4*z*u^2*(1+2*z^2)*reciprocal
  have h₂ : (4*t^2+e^2) * den z^2 =
      4*z^2*(1-z^2)*(den z+1)^2 + (1-2*z^2)^2 * den z^2 := by
    rw [add_mul, mul_assoc 4, ← mul_pow, scaled_t, mul_pow, mul_pow, u_sq,e]
    ring
  unfold value
  have hcap : 0 < 4*t^2+e^2 := by have := t_pos; positivity
  rw [div_pow, Real.sq_sqrt hcap.le, div_eq_iff hcap.ne']
  apply mul_right_cancel₀ (pow_pos hd 2).ne'
  rw [← mul_pow, h₁, mul_assoc (squareValue z), h₂]
  exact reduce z z_root

theorem square_lower {x : ℝ} (hl : 45/100 < x) (hr : x < 46/100) :
    13/4 ≤ squareValue x := by
  have h₁ : (45/100:ℝ)^2 ≤ x^2 := pow_le_pow_left₀ (by norm_num) hl.le 2
  have h₂ : x^4 ≤ (1/2:ℝ)^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h₃ := mul_le_mul h₁ (show (1:ℝ) ≤ 3-4*x by linarith) zero_le_one (sq_nonneg x)
  have h₄ := mul_le_mul h₂ (show 1-2*x ≤ 1/10 by linarith)
    (show 0 ≤ 1-2*x by linarith) (by norm_num)
  have h₅ := mul_nonneg (show 0 ≤ x^8 by positivity) (show 0 ≤ 1-2*x by linarith)
  unfold squareValue
  linarith only [h₃,h₄,h₅,hr]

end QubitSettings.FiveRoot
