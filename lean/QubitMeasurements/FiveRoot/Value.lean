import QubitMeasurements.Five
import QubitMeasurements.FiveRoot.Horner

/-!
# Greatest-root characterization of the five-setting radius

The statement of `R_five` is the original conjecture of Nechita and Laurent.
The only input about the optimum is `R_five_exact`.
-/

namespace QubitSettings
open FiveRoot Five

theorem R_five_squared_greatest :
    IsGreatest {x : ℝ | J x = 0} ((R 5)^2) := by
  rw [R_five_exact, square_value]
  exact greatest (square_lower z_bounds.1 z_bounds.2) (annihilate z_root)

private lemma even_poly (r : ℝ) :
    J (r^2) =
      4096 * r ^ 22 - 149504 * r ^ 20 + 2273088 * r ^ 18 - 19266896 * r ^ 16
        + 103412864 * r ^ 14 - 370167904 * r ^ 12 + 875944512 * r ^ 10 - 1278013064 * r ^ 8
        + 996522896 * r ^ 6 - 405658244 * r ^ 4 + 421404504 * r ^ 2 - 396011825 := by
  unfold J
  ring

/-- The five-vector maximum is the largest real root of the original degree-22 polynomial. -/
theorem R_five :
    IsGreatest
      {r : ℝ | 4096 * r ^ 22 - 149504 * r ^ 20 + 2273088 * r ^ 18 - 19266896 * r ^ 16
        + 103412864 * r ^ 14 - 370167904 * r ^ 12 + 875944512 * r ^ 10 - 1278013064 * r ^ 8
        + 996522896 * r ^ 6 - 405658244 * r ^ 4 + 421404504 * r ^ 2 - 396011825 = 0}
      (R 5) := by
  simp only [← even_poly]
  refine ⟨R_five_squared_greatest.1, fun r hr => ?_⟩
  have h : r^2 ≤ R 5 ^ 2 := R_five_squared_greatest.2 hr
  have hp : 0 < R 5 := by
    rw [R_five_exact, value]
    have := v_pos
    have := t_pos
    have := z_pos
    have := e_pos
    exact div_pos (by positivity) cap_pos
  nlinarith

end QubitSettings
