import QubitMeasurements.Five
import QubitMeasurements.FiveOrbit.Coordinates
import QubitMeasurements.FiveOrbit.Fiber
import QubitMeasurements.FiveOrbit.Shear

/-!
# All maximizing five-tuples

The vector classification behind Theorem 1.1 of Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut
Certificates*, §§3, 5, https://doi.org/10.5281/zenodo.25574378.
The vector problem and its normalization are those of Nechita and Laurent.

The value proof used a selected optimizer. Here the selection preserves
all column lengths and linear relations of the given optimizer. After
the equality analysis, two signed sums force the map back to be orthogonal.
The correspondence with sharp qubit measurements is a separate question.
-/

open scoped RealInnerProductSpace

namespace QubitSettings

namespace Five.Orbit

local notation "V" => EuclideanSpace ℝ (Fin 3)

private lemma regular {x : Fin 5 → V} (hf : maxSignedSum x ≤ 1)
    (hl : normSum x = R 5) (he : ExtremeGram x) : Regular x :=
  ⟨cap_of_optimal hf hl, hl, by rw [hl]; exact R_five_sq_lt_four R_six,
    full_span_of_optimal R_six hf hl, ne_zero_of_optimal R_four hf hl,
    fun _ _ hij => not_parallel_of_optimal R_four hf hl hij,
    partner_of_optimal hf hl, he⟩

/-- Retain the permutation and signs through the cut and equality steps. -/
lemma aligned {y : Fin 5 → V} (hy : Regular y) :
    ∃ (U : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 5)) (s : Fin 5 → ℤˣ),
      ∀ i, U (s i • y (σ i)) = witness i := by
  obtain ⟨h8, hd⟩ := hy.cuts
  obtain ⟨σ, s, hg⟩ := Cuts.permutation_of_contacts hy.partner h8 hd
  obtain ⟨hf, hl⟩ := switch_feasible hy.cap.le σ.bijective s
  obtain ⟨U, hU⟩ := canonical hf (hl.trans hy.length) hg
  exact ⟨U, σ, s, hU⟩

/-- The linear map back to the original optimizer agrees on all columns
with a common orthogonal transformation. -/
theorem transport {x y : Fin 5 → V} (hf : maxSignedSum x ≤ 1)
    (hy : Regular y) (hl : ∀ i, ‖x i‖ = ‖y i‖)
    (A : V →ₗ[ℝ] V) (hA : ∀ i, x i = A (y i)) :
    ∃ P : V ≃ₗᵢ[ℝ] V, ∀ i, P (y i) = x i := by
  obtain ⟨U, σ, s, hU⟩ := aligned hy
  let T := A.comp U.symm.toLinearEquiv.toLinearMap
  have ht (i) : T (witness i) = s i • x (σ i) := by
    change A (U.symm (witness i)) = _
    rw [← hU, U.symm_apply_apply, hA, map_zsmul_unit]
  have hn (i) : ‖T (witness i)‖ = ‖witness i‖ := by
    rw [ht, ← hU, U.norm_map, norm_units_zsmul, norm_units_zsmul, hl]
  have hc : maxSignedSum (fun i => T (witness i)) ≤ 1 := by
    simp_rw [ht]
    exact (switch_feasible hf σ.bijective s).1
  obtain ⟨O, ho⟩ := witness_rigid T hn hc
  refine ⟨U.trans O, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective j
  have h : (U.trans O) (s i • y (σ i)) = s i • x (σ i) := by
    change O (U _) = _
    rw [hU, ho, ht]
  rcases Int.units_eq_one_or (s i) with hs | hs <;>
    simpa [hs, Units.smul_def] using h

/-- Every optimizer has an extreme Gram matrix at its given diagonal.
Consequently the contact and slack theorems apply to the original tuple. -/
theorem regular_of_optimal {x : Fin 5 → V} (hf : maxSignedSum x ≤ 1)
    (hl : normSum x = R 5) : Regular x := by
  obtain ⟨y, hfy, hly, he, hn, A, hA⟩ := select_extreme hf hl R_six
  obtain ⟨P, hp⟩ := transport hf (regular hfy hly he) hn A hA
  refine regular hf hl ?_
  intro u v hu hv hlu hlv hm
  refine he u v hu hv (fun i => (hlu i).trans (hn i)) (fun i => (hlv i).trans (hn i)) ?_
  intro i j
  rw [hm, ← hp i, ← hp j, P.inner_map_map]

end Five.Orbit

/-- Every optimizer of the five-vector problem is a signed permutation of
the normalized reference tuple up to one common orthogonal map, and every
tuple of this form is optimal. -/
theorem R_five_optimizers (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) :
    maxSignedSum x ≤ 1 ∧ normSum x = R 5 ↔
      ∃ (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
        (σ : Equiv.Perm (Fin 5)) (s : Fin 5 → ℤˣ),
        ∀ i, O (x i) = s i • Five.witness (σ i) := by
  constructor
  · rintro ⟨hf, hl⟩
    obtain ⟨O, σ, s, ho⟩ := Five.Orbit.aligned (Five.Orbit.regular_of_optimal hf hl)
    refine ⟨O, σ.symm, fun j => (s (σ.symm j))⁻¹, fun j => ?_⟩
    rw [← ho, σ.apply_symm_apply]
    simp only [Units.smul_def, map_zsmul]
    exact (inv_smul_smul (s (σ.symm j)) (O (x j))).symm
  · rintro ⟨O, σ, s, ho⟩
    obtain ⟨hc, hl⟩ := Five.switch_feasible Five.witness_spec.1.le σ.bijective s
    have h : (fun i => s i • Five.witness (σ i)) = fun i => O (x i) := funext fun i => (ho i).symm
    rw [h] at hc hl
    constructor
    · refine maxSignedSum_le_iff.mpr fun ε => ?_
      rw [← O.norm_map, map_sum]
      simpa only [Units.smul_def, map_zsmul] using maxSignedSum_le_iff.mp hc ε
    · simpa only [normSum, O.norm_map] using hl.trans (Five.witness_spec.2.trans R_five_exact.symm)

end QubitSettings
