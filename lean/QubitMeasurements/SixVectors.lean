import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import QubitMeasurements.CutSix.Contraction

/-!
# Six vectors in `ℝ³`

The inequality `2L² + 3Q ≤ 9M²` for `L = ∑ᵢ ‖xᵢ‖`, `Q = ∑ᵢ ‖xᵢ‖²`,
`M = max_ε ‖∑ᵢ εᵢxᵢ‖`, and the tetrahedral configuration.  The cut-polytope input is `CutSix.contraction_mem_cut`.
-/

namespace SixVec

/-- The frame estimate `tr(B)² ≤ 3 tr(B²)` for `B = ∑ᵢ lᵢ uᵢuᵢᵀ`. -/
lemma frame_bound {n : ℕ} (l : Fin n → ℝ) (u : Fin n → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ i, ‖u i‖ = 1) :
    (∑ i, l i) ^ 2 ≤ 3 * ∑ i, ∑ j, l i * l j * inner ℝ (u i) (u j) ^ 2 := by
  have h1 : ∑ i, ∑ j, l i * l j * inner ℝ (u i) (u j) ^ 2
      = ∑ a : Fin 3, ∑ b : Fin 3, (∑ i, l i * (u i a * u i b)) ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, sq, Finset.sum_mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
    ring
  have h2 : ∑ i, l i = ∑ a : Fin 3, ∑ i, l i * (u i a * u i a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hu i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    rw [← Finset.mul_sum]
    simp only [Real.norm_eq_abs, sq_abs] at this
    simp only [← sq]
    rw [this, mul_one]
  rw [h1, h2]
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (∑ i, l i * (u i 0 * u i 0) - ∑ i, l i * (u i 1 * u i 1)),
    sq_nonneg (∑ i, l i * (u i 0 * u i 0) - ∑ i, l i * (u i 2 * u i 2)),
    sq_nonneg (∑ i, l i * (u i 1 * u i 1) - ∑ i, l i * (u i 2 * u i 2)),
    sq_nonneg (∑ i, l i * (u i 0 * u i 1)), sq_nonneg (∑ i, l i * (u i 0 * u i 2)),
    sq_nonneg (∑ i, l i * (u i 1 * u i 0)), sq_nonneg (∑ i, l i * (u i 1 * u i 2)),
    sq_nonneg (∑ i, l i * (u i 2 * u i 0)), sq_nonneg (∑ i, l i * (u i 2 * u i 1))]

/-- **The structural inequality `2L² + 3Q ≤ 9M²`**, for any bound `b` on the
signed sums. -/
lemma six_structural {x : Fin 6 → EuclideanSpace ℝ (Fin 3)} {b : ℝ}
    (hx : ∀ ε : Fin 6 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ b) :
    2 * (∑ i, ‖x i‖) ^ 2 + 3 * ∑ i, ‖x i‖ ^ 2 ≤ 9 * b ^ 2 := by
  have hu : ∀ i, ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ x i = ‖x i‖ • u := by
    intro i
    by_cases h : x i = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · exact ⟨‖x i‖⁻¹ • x i, by simp [norm_smul, h], by simp [smul_smul, h]⟩
  choose u hu1 hu2 using hu
  have hC := CutSix.contraction_mem_cut (Matrix.posSemidef_gram ℝ u)
    (fun i => by simp [Matrix.gram_apply, hu1 i])
  have hconv : Convex ℝ {C : Matrix (Fin 6) (Fin 6) ℝ |
      ∑ i, ∑ j, C i j * inner ℝ (x i) (x j) ≤ b ^ 2} := by
    intro A hA B hB s t hs ht hst
    simp only [Set.mem_ofPred_eq] at *
    have : ∑ i, ∑ j, (s • A + t • B) i j * inner ℝ (x i) (x j)
        = s * ∑ i, ∑ j, A i j * inner ℝ (x i) (x j)
          + t * ∑ i, ∑ j, B i j * inner ℝ (x i) (x j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp; ring
    rw [this]
    calc _ ≤ s * b ^ 2 + t * b ^ 2 := by gcongr
      _ = b ^ 2 := by rw [← add_mul, hst, one_mul]
  have hmem := convexHull_min (t := {C : Matrix (Fin 6) (Fin 6) ℝ |
      ∑ i, ∑ j, C i j * inner ℝ (x i) (x j) ≤ b ^ 2}) ?_ hconv hC
  · have hfr := frame_bound (fun i => ‖x i‖) u hu1
    have hexp : ∑ i, ∑ j, ((1 / 3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)
        + (2 / 3 : ℝ) • Matrix.gram ℝ u) i j * inner ℝ (x i) (x j)
        = 1 / 3 * ∑ i, ‖x i‖ ^ 2
          + 2 / 3 * ∑ i, ∑ j, ‖x i‖ * ‖x j‖ * inner ℝ (u i) (u j) ^ 2 := by
      have h1 : ∀ i j, inner ℝ (x i) (x j) = ‖x i‖ * ‖x j‖ * inner ℝ (u i) (u j) := by
        intro i j
        conv_lhs => rw [hu2 i, hu2 j]
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      have h2 : ∑ i, ‖x i‖ ^ 2 = ∑ i, ∑ j, (1 : Matrix (Fin 6) (Fin 6) ℝ) i j
          * inner ℝ (x i) (x j) := by
        simp [Matrix.one_apply]
      rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1 i j]
      simp [Matrix.gram_apply]
      ring
    have hmem' := hmem.out
    rw [hexp] at hmem'
    linarith
  · rintro _ ⟨ε, rfl⟩
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hx ε)
    have h := pow_le_pow_left₀ (norm_nonneg _) (hx ε) 2
    refine le_trans (le_of_eq ?_) h
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
      real_inner_smul_right, Matrix.of_apply]
    ring

/-- the six edge directions of a regular tetrahedron, before scaling by `1/√20` -/
def tetra : Fin 6 → Fin 3 → ℤ :=
  ![![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1]]

/-- `‖∑ᵢ εᵢ vᵢ‖² ≤ 20` for the unscaled vectors, over all 64 sign patterns. -/
lemma tetra_bound : ∀ ε : Fin 6 → ℤˣ, ∑ a, (∑ i, (ε i : ℤ) * tetra i a) ^ 2 ≤ 20 := by
  decide +kernel

/-- An optimal configuration: the six edge directions of a regular tetrahedron, of length `1/√10`. -/
noncomputable def xtetra (i : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a => (√20)⁻¹ * (tetra i a : ℝ)

end SixVec
