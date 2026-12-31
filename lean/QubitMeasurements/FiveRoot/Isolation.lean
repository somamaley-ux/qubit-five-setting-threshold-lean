import QubitMeasurements.Five.Witness

/-!
# Isolation of the largest root in the squared radius

The coefficients at 10 give positivity to its right. On [13/4,10)
the substitution x = 10 - 27/(t+4) with t ≥ 0 makes every nonconstant
coefficient of the cleared polynomial positive.
-/

noncomputable section
namespace QubitSettings.FiveRoot

def J (x : ℝ) : ℝ :=
  4096*x^11 - 149504*x^10 + 2273088*x^9 - 19266896*x^8 + 103412864*x^7 -
  370167904*x^6 + 875944512*x^5 - 1278013064*x^4 + 996522896*x^3 -
  405658244*x^2 + 421404504*x - 396011825

private def tailPoly (u : ℝ) : ℝ :=
  693231664815 + 713264052424*u + 1014548110236*u^2 + 840939232336*u^3 +
  381759196536*u^4 + 105828788672*u^5 + 19137615776*u^6 + 2321497984*u^7 +
  188383024*u^8 + 9850688*u^9 + 301056*u^10 + 4096*u^11

private lemma shift (u : ℝ) : J (10+u) = tailPoly u := by
  unfold J tailPoly
  ring

private lemma tail_pos {x : ℝ} (hx : 10 ≤ x) : 0 < J x := by
  have hu := sub_nonneg.mpr hx
  rw [show x = 10 + (x-10) by ring, shift, tailPoly]
  positivity

private def Q (t : ℝ) : ℝ :=
  1742972228352*t + (191451737655936*t^2 + 1687985009749296*t^3 +
  6947374702593024*t^4 + 14086428652088352*t^5 + 15555655855625184*t^6 +
  9886454857532664*t^7 + 3528266896287936*t^8 + 579324260781324*t^9 +
  11244063836412*t^10 + 693231664815*t^11)

private lemma Q_strict : StrictMonoOn Q (Set.Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  unfold Q
  exact add_lt_add_of_lt_of_le (by gcongr) (by gcongr)

set_option maxHeartbeats 800000 in
private lemma transform {t : ℝ} (ht : 0 ≤ t) :
    (t+4)^11 * J (10 - 27/(t+4)) = Q t - 3712388087808 := by
  rw [sub_eq_add_neg, shift]
  unfold tailPoly Q
  field_simp
  ring

private lemma parameter {x : ℝ} (hx : 13/4 ≤ x) (h : J x = 0) :
    ∃ t ∈ Set.Ici (0 : ℝ), Q t = 3712388087808 ∧ x = 10 - 27/(t+4) := by
  have hu : x < 10 := lt_of_not_ge fun h' => (tail_pos h').ne' h
  let t := 27/(10-x) - 4
  have ht : 0 ≤ t := sub_nonneg.mpr ((le_div_iff₀ (sub_pos.mpr hu)).mpr (by linarith))
  have he : x = 10 - 27/(t+4) := by
    unfold t
    rw [sub_add_cancel, div_div_eq_mul_div]
    field_simp
    ring
  refine ⟨t,ht,sub_eq_zero.mp ?_,he⟩
  rw [← transform ht, ← he, h, mul_zero]

/-- Any root on the specified ray is the greatest real root of J. -/
theorem greatest {y : ℝ} (hy : 13/4 ≤ y) (h : J y = 0) :
    IsGreatest {x : ℝ | J x = 0} y := by
  refine ⟨h,fun x hx => ?_⟩
  by_cases hl : 13/4 ≤ x
  · obtain ⟨s,hs,hs',hxs⟩ := parameter hl hx
    obtain ⟨t,ht,ht',hyt⟩ := parameter hy h
    rw [hxs,hyt,Q_strict.injOn hs ht (hs'.trans ht'.symm)]
  · exact (lt_of_not_ge hl).le.trans hy

end QubitSettings.FiveRoot
