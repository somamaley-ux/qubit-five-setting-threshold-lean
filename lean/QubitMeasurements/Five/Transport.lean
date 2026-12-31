import QubitMeasurements.Five.Reduction

/-!
# Signed permutations of a five-column Gram matrix

An off-diagonal expansion by three normals can be transported to (5.1).
The column switch acts on vectors. Independent whole-row switches cancel
inside each rank-one term.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

variable {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} {A B C : Fin 5 → ℤ}

/-- Coefficient comparison in the representation (5.4), off the diagonal. -/
def GramRows (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) (A B C : Fin 5 → ℤ) : Prop :=
  ∃ α β δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < δ ∧ ∀ i j, i ≠ j →
    ⟪x i, x j⟫ = -(α * A i * A j + β * B i * B j + δ * C i * C j)

lemma GramRows.rotate (h : GramRows x A B C) : GramRows x B C A := by
  obtain ⟨α, β, δ, ha, hb, hd, h⟩ := h
  refine ⟨β, δ, α, hb, hd, ha, fun i j hij => ?_⟩
  rw [h i j hij]
  ring

lemma GramRows.swap (h : GramRows x A B C) : GramRows x A C B := by
  obtain ⟨α, β, δ, ha, hb, hd, h⟩ := h
  refine ⟨α, δ, β, ha, hd, hb, fun i j hij => ?_⟩
  rw [h i j hij]
  ring

lemma switch_feasible (h : maxSignedSum x ≤ 1) {σ : Fin 5 → Fin 5}
    (hσ : Function.Bijective σ) (s : Fin 5 → ℤˣ) :
    maxSignedSum (fun i => s i • x (σ i)) ≤ 1 ∧
      normSum (fun i => s i • x (σ i)) = normSum x := by
  let f := Equiv.ofBijective σ hσ
  constructor
  · refine maxSignedSum_le_iff.mpr fun ε => ?_
    have ht := maxSignedSum_le_iff.mp h (fun j => ε (f.symm j) * s (f.symm j))
    rw [← Equiv.sum_comp f] at ht
    change ‖∑ i, ε i • s i • x (f i)‖ ≤ 1
    simpa only [Equiv.symm_apply_apply, mul_smul] using ht
  · have hn (i : Fin 5) : ‖s i • x (σ i)‖ = ‖x (σ i)‖ := by
      rcases Int.units_eq_one_or (s i) with hi | hi <;> simp [hi, Units.smul_def]
    simp only [normSum, hn]
    exact Equiv.sum_comp f (fun i => ‖x i‖)

private lemma switch_term {s : Fin 5 → ℤˣ} {σ : Fin 5 → Fin 5}
    {D : Fin 5 → ℤ} {u : ℤˣ} (h : ∀ i, (s i : ℤ) * A (σ i) = (u : ℤ) * D i)
    (i j : Fin 5) :
    ((s i : ℤ) : ℝ) * A (σ i) * (((s j : ℤ) : ℝ) * A (σ j)) = (D i : ℝ) * D j := by
  have hu : (u : ℤ) * (u : ℤ) = 1 := by
    rcases Int.units_eq_one_or u with hu | hu <;> simp [hu]
  exact_mod_cast (show (s i : ℤ) * A (σ i) * ((s j : ℤ) * A (σ j)) = D i * D j by
    rw [h i, h j, mul_mul_mul_comm, hu, one_mul])

lemma GramRows.transport (h : GramRows x A B C) {σ : Fin 5 → Fin 5}
    (hσ : Function.Bijective σ) {s : Fin 5 → ℤˣ} {u v w : ℤˣ} {D F G : Fin 5 → ℤ}
    (h₁ : ∀ i, (s i : ℤ) * A (σ i) = (u : ℤ) * D i)
    (h₂ : ∀ i, (s i : ℤ) * B (σ i) = (v : ℤ) * F i)
    (h₃ : ∀ i, (s i : ℤ) * C (σ i) = (w : ℤ) * G i) :
    GramRows (fun i => s i • x (σ i)) D F G := by
  obtain ⟨α, β, δ, ha, hb, hd, h⟩ := h
  refine ⟨α, β, δ, ha, hb, hd, fun i j hij => ?_⟩
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
    real_inner_smul_right, h _ _ (hσ.1.ne hij)]
  linear_combination -α * switch_term h₁ i j - β * switch_term h₂ i j - δ * switch_term h₃ i j

lemma threeNormals_of_aligned
    (h : GramRows x ![-1, -1, 0, 1, 0] ![-1, -1, 1, 0, 0] ![0, 0, 1, -1, -1]) :
    ThreeNormals x := by
  obtain ⟨α, β, δ, ha, hb, hd, h⟩ := h
  refine ⟨α, β, δ, ha, hb, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [h _ _ (by decide)]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

end QubitSettings.Five
