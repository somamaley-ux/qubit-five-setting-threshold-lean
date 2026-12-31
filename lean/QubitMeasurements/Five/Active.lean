import QubitMeasurements.Five.Certificate
import QubitMeasurements.Five.Correction
import QubitMeasurements.Five.Count
import QubitMeasurements.Five.Peeling
import QubitMeasurements.Five.RowMotion
import QubitMeasurements.Five.Sphere

/-!
# Contacts and the cut decomposition at an extreme optimizer

For the value theorem of Amos J. Maley (§§3, 5), one optimizer suffices.
Here fixed-diagonal extremality turns a motion in the row space into an
infinitesimal rotation. The resulting injection supplies both the contact
count and the dimension bound for the cut decomposition.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

local notation "E" => EuclideanSpace ℝ (Fin 3)

theorem rigid_motion {x : Fin 5 → E} (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 5)
    (hn : ∀ i, x i ≠ 0) (hx : Submodule.span ℝ (Set.range x) = ⊤)
    (ht : normSum x ^ 2 < 4) (he : ExtremeGram x)
    (y : Fin 5 → E) (hd : ∀ i, ⟪x i, y i⟫ = 0)
    (hc : ∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
      ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ = 0) :
    ∀ i j, ⟪x i, y j⟫ + ⟪x j, y i⟫ = 0 := by
  obtain ⟨A, hA⟩ := motion_factors hf hl hn hx ht y hd (fun ε h => (hc ε h).le)
  simp only [hA] at hd hc ⊢
  refine row_motion he hf A hd fun ε h => ?_
  simpa only [Units.smul_def, map_sum, map_zsmul] using hc ε h

open Cuts

/-- The space of quadratics vanishing on the contacts has dimension at
most three. Repeated subtraction of supported slacks therefore gives
the representation needed in (5.4). -/
theorem threeSlacks_of_tests {x : Fin 5 → E} {p : Fin 3 → Fin 5}
    (hf : maxSignedSum x ≤ 1) (hinj : Function.Injective (contactTests x p))
    (hp : ∀ i, ∃ j, i ≠ j ∧ ⟪x i, x j⟫ ≠ 0) :
    ThreeSlacks x := by
  let f := fun ε : Fin 5 → ℤˣ => 1 - ‖∑ i, ε i • x i‖ ^ 2
  have hq : f ∈ quadratics := by
    have h := eval_mem x (fun i => -x i) 1
    simpa only [f, Units.smul_def, smul_neg, Finset.sum_neg_distrib, inner_neg_right,
      real_inner_self_eq_norm_sq, neg_add_eq_sub] using h
  have hn (ε) : 0 ≤ f ε := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp hf ε) 2
    exact sub_nonneg.mpr (by simpa using h)
  obtain ⟨j,hj,ho⟩ := hp 0
  refine peel_three quadratics slack_mem supported_slack hq hn (deficit_ne_zero hj ho) ?_
  refine face_bound hinj quadratics _ quadratics_dim (eval_mem x)
    (fun _ hg => hg.1) ?_
  intro g hg ε hε
  exact hg.2 ε (by simp [hε])

end QubitSettings.Five
