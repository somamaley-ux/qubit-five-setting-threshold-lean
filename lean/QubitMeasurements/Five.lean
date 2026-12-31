import QubitMeasurements.MainResults
import QubitMeasurements.Five.Active
import QubitMeasurements.Five.Isolated
import QubitMeasurements.Five.Rank

/-!
# Five vectors

Formalization of Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*,
https://doi.org/10.5281/zenodo.25574378, Theorem 1.1 and §§3, 5.
The vector conventions follow Nechita and Laurent.

* `fiveValue_le_R` gives the exact lower bound.
* `Five.exists_regular` selects an optimizer for a rigidity argument.
* `Five.Regular.cuts` supplies the contact count and (5.4) for this class
  of optimizers. This suffices for the value without a uniqueness result.
* `R_five_exact` computes the vector maximum. The visibility in the paper is
  its reciprocal.
-/

namespace QubitSettings

namespace Five

/-- Properties available before the active-cut argument. -/
structure Regular (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) : Prop where
  cap : maxSignedSum x = 1
  length : normSum x = R 5
  trace_lt : normSum x ^ 2 < 4
  span : Submodule.span ℝ (Set.range x) = ⊤
  nonzero : ∀ i, x i ≠ 0
  distinct : ∀ i j, i ≠ j → ∀ r : ℝ, x i ≠ r • x j
  partner : ∀ i, ∃ j, i ≠ j ∧ inner ℝ (x i) (x j) ≠ 0
  extreme : ExtremeGram x

lemma partner_of_optimal {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 5) (i : Fin 5) :
    ∃ j, i ≠ j ∧ inner ℝ (x i) (x j) ≠ 0 := by
  obtain ⟨j, hj, h⟩ := not_isolated_of_optimal (@SixVec.six_structural) hf hl i
  exact ⟨j, hj.symm, h⟩

theorem exists_regular : ∃ x, Regular x := by
  obtain ⟨x, hx, hl, he⟩ := exists_extreme
  exact ⟨x, hx, hl, by rw [hl]; exact R_five_sq_lt_four R_six,
    full_span_of_optimal R_six hx.le hl, ne_zero_of_optimal R_four hx.le hl,
    fun _ _ hij => not_parallel_of_optimal R_four hx.le hl hij,
    partner_of_optimal hx.le hl, he⟩

/-- The full-rank extreme optimizer has enough independent contact tests
for both the contact count and the three-term decomposition. -/
theorem Regular.tests {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} (h : Regular x) :
    ∃ p : Fin 3 → Fin 5, Function.Injective (contactTests x p) :=
  contactTests_injective h.span
    (rigid_motion h.cap.le h.length h.nonzero h.span h.trace_lt h.extreme)
    (no_uniform_decrease h.cap.le h.length h.nonzero)

/-- Both cut conditions hold for each optimizer selected as above. -/
theorem Regular.cuts {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} (h : Regular x) :
    Cuts.EightContacts x ∧ Cuts.ThreeSlacks x := by
  obtain ⟨_, hinj⟩ := h.tests
  exact ⟨eight_of_tests hinj, threeSlacks_of_tests h.cap.le hinj h.partner⟩

end Five

open Five.Cuts

/-- The five-setting value follows from eight contacts and the three-term
cut representation (5.4) at one optimizer. -/
theorem R_five_of_cuts {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 5)
    (h8 : EightContacts x) (hd : ThreeSlacks x) :
    R 5 = Five.value := by
  obtain ⟨y, hy, hyl, hg⟩ :=
    align_of_contacts hf (Five.partner_of_optimal hf hl) h8 hd
  exact Five.R_five_of_threeNormals ⟨y, hy, hyl.trans hl, hg⟩

/-- Reduction to the selected maximizers. -/
theorem R_five_of_rigidity
    (h : ∀ x, Five.Regular x → EightContacts x ∧ ThreeSlacks x) :
    R 5 = Five.value := by
  obtain ⟨x, hx⟩ := Five.exists_regular
  exact R_five_of_cuts hx.cap.le hx.length (h x hx).1 (h x hx).2

/-- Global upper bound in the same normalization as the explicit witness. -/
theorem R_five_le_value : R 5 ≤ Five.value :=
  (R_five_of_rigidity fun _ h => h.cuts).le

/-- The exact five-vector maximum of Maley, Theorem 1.1, in vector form. -/
theorem R_five_exact : R 5 = Five.value :=
  le_antisymm R_five_le_value fiveValue_le_R

end QubitSettings
