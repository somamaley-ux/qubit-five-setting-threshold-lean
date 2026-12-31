import QubitMeasurements.Basic

/-!
# A positive triangle or pentagon in the deficit

At a maximum of the deficit, let `m` record the five neighbors and `b` the
remaining ten values, indexed by unordered pairs. The degree identities force
a positive facet that can be subtracted in the reduction to (5.4) of
Amos J. Maley, *Extremal Binary Qubit Measurements: Rigidity, Thresholds,
and Cut Certificates*.
-/

namespace QubitSettings.Five.Cuts

/-- If some neighbor vanishes, two positive neighbors have a positive edge.
Weighting each positive vertex by the maximum avoids counting its support. -/
theorem star {p c : ℝ} {m : Fin 5 → ℝ} {b : Fin 5 → Fin 5 → ℝ}
    (hp : 0 < p) (hm : ∀ i, 0 ≤ m i) (hle : ∀ i, m i ≤ p)
    (hb : ∀ i j, 0 ≤ b i j) (hs : ∀ i j, b i j = b j i) (hd : ∀ i, b i i = 0)
    (hdeg : ∀ i, ∑ j, b i j = m i + c) (hsum : ∑ i, m i = 2 * p + c) :
    (∀ i, 0 < m i) ∨ ∃ i j, 0 < m i ∧ 0 < m j ∧ 0 < b i j := by
  by_cases ha : ∀ i, 0 < m i
  · exact Or.inl ha
  right
  push Not at ha
  obtain ⟨k, hk⟩ := ha
  have hc : 0 ≤ c := by
    have h : 0 ≤ ∑ j, b k j := Finset.sum_nonneg fun j _ => hb k j
    rw [hdeg] at h
    linarith
  by_contra! he
  let w (i : Fin 5) := if 0 < m i then p else 0
  have hw : 2 * p + c ≤ ∑ i, w i := by
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold w
    split
    · exact hle i
    · linarith
  have hw' (i : Fin 5) : w i * m i = p * m i := by
    by_cases hi : 0 < m i
    · simp [w, hi]
    · rw [le_antisymm (not_lt.mp hi) (hm i), mul_zero, mul_zero]
  let f (i j : Fin 5) := w i * b i j
  have hedge (i j : Fin 5) : f i j + f j i ≤ p * b i j := by
    unfold f
    by_cases hij : i = j
    · subst j
      simp [hd]
    rw [hs j i]
    by_cases hi : 0 < m i <;> by_cases hj : 0 < m j
    · rw [le_antisymm (he i j hi hj) (hb i j)]
      simp
    · simp [w, hi, hj]
    · simp [w, hi, hj]
    · simpa [w, hi, hj] using mul_nonneg hp.le (hb i j)
  have hf : (∑ i, ∑ j, f i j) = p * (2 * p + c) + (∑ i, w i) * c := by
    calc
      _ = ∑ i, (p * m i + w i * c) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [f, ← Finset.mul_sum, hdeg, mul_add, hw']
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum]
  have ht : (∑ i, ∑ j, b i j) = 2 * p + c + 5 * c := by
    simp [hdeg, Finset.sum_add_distrib, hsum]
  have hu : (∑ i, ∑ j, (f i j + f j i)) ≤ ∑ i, ∑ j, p * b i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hedge i j
  have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hu
  rw [hswap, hf, ht] at hu
  linarith only [hu, mul_le_mul_of_nonneg_right hw hc, sq_pos_of_pos hp, sq_nonneg c]

end QubitSettings.Five.Cuts
