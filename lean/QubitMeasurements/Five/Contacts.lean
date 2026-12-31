import QubitMeasurements.Five.Label

/-!
# From contacts to the exclusion count

For the positive three-term decomposition (5.4) of Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates*,
every contact avoids all three exclusion sets. The final sign is fixed positive
to index the sixteen antipodal pairs.
-/

namespace QubitSettings.Five.Cuts

/-- The slack `(r ⋅ ε)² - 1` of a facet row. -/
noncomputable def slack (r : Row) (ε : Fin 5 → ℤˣ) : ℝ :=
  ‖∑ i, ε i • (entrySign r i : ℝ)‖ ^ 2 - 1

/-- The signed dot product is the support size minus twice the disagreements. -/
lemma row_sum (r : Row) (s : ℕ) :
    (∑ i, switchAt s i • (entrySign r i : ℝ)) =
      (((bits 5 r.support : ℤ) - 2 * bits 5 (mismatch r s) : ℤ) : ℝ) := by
  have aux (u : ℕ) : (bits 5 u : ℝ) =
      ∑ i : Fin 5, if u.testBit i.val then (1 : ℝ) else 0 := by
    rw [← block_card, block, Finset.sum_boole]
  push_cast
  rw [aux, aux, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [switchAt, entrySign, mismatch, Nat.testBit_and, Nat.testBit_xor]
  cases r.support.testBit i.val <;> cases r.neg.testBit i.val <;>
    cases s.testBit i.val <;> norm_num [Units.smul_def]

lemma excludes_iff (r : Row) (s : ℕ) :
    excludes r s ↔ 0 < slack r (switchAt s) := by
  rw [excludes, decide_eq_true_eq, slack, row_sum, Real.norm_eq_abs, sq_abs, sub_pos]
  norm_cast

lemma slack_nonneg {r : Row} (hr : r ∈ rows) (s : ℕ) :
    0 ≤ slack r (switchAt s) := by
  have odd : rows.all (fun r => bits 5 r.support == 3 || bits 5 r.support == 5) := by
    decide +kernel
  have hw := List.all_eq_true.mp odd r hr
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  have hn : (bits 5 r.support : ℤ) - 2 * bits 5 (mismatch r s) ≠ 0 := by omega
  have hs := sq_pos_of_ne_zero hn
  rw [slack, row_sum, Real.norm_eq_abs, sq_abs, sub_nonneg]
  exact_mod_cast (show (1 : ℤ) ≤ ((bits 5 r.support : ℤ) - 2 * bits 5 (mismatch r s))^2 by
    omega)

/-- At least eight contact pairs among the sixteen sign representatives. -/
def EightContacts (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  8 ≤ (List.range 16).countP (fun s => decide (‖∑ i, switchAt s i • x i‖ = 1))

private lemma count_disjoint (l : List ℕ) (p q : ℕ → Bool)
    (h : ∀ s, p s = true → q s = false) :
    l.countP p + l.countP q ≤ l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    by_cases hs : p s
    · rw [if_pos hs, if_neg (by simp [h s hs])]
      omega
    · rw [if_neg hs]
      split <;> omega

/-- The positive slack representation and the contact count force the
exclusion-count hypothesis of `classification`. -/
lemma few_excluded {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} {a b c : Row}
    (ha : a ∈ rows) (hb : b ∈ rows) (hc : c ∈ rows)
    {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (h : ∀ ε : Fin 5 → ℤˣ, 1 - ‖∑ i, ε i • x i‖ ^ 2 =
      α * slack a ε + β * slack b ε + δ * slack c ε)
    (h8 : EightContacts x) :
    (List.range 16).countP (fun s => excludes a s || excludes b s || excludes c s) ≤ 8 := by
  have hcount := count_disjoint (List.range 16)
    (fun s => decide (‖∑ i, switchAt s i • x i‖ = 1))
    (fun s => excludes a s || excludes b s || excludes c s) (by
      intro s hs
      have he := h (switchAt s)
      rw [of_decide_eq_true hs] at he
      have h₁ := mul_nonneg hα.le (slack_nonneg ha s)
      have h₂ := mul_nonneg hβ.le (slack_nonneg hb s)
      have h₃ := mul_nonneg hδ.le (slack_nonneg hc s)
      apply Bool.eq_false_iff.mpr
      intro htrue
      simp only [Bool.or_eq_true, excludes_iff] at htrue
      rcases htrue with (ht | ht) | ht
      · linarith only [he, h₁, h₂, h₃, mul_pos hα ht]
      · linarith only [he, h₁, h₂, h₃, mul_pos hβ ht]
      · linarith only [he, h₁, h₂, h₃, mul_pos hδ ht])
  rw [List.length_range] at hcount
  unfold EightContacts at h8
  omega

end QubitSettings.Five.Cuts
