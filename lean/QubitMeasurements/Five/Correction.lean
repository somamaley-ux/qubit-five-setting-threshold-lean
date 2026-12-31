import QubitMeasurements.Five.Frame
import QubitMeasurements.Five.Variation

/-!
# Rigidity transverse to the row space

An explicit acceleration for the active-contact argument of Maley, §3.2.
The residual of the weighted projection has energy w. If w is positive,
its contribution to the length variation and the trace of the inverse
frame correction add up to 4w. The cost at the signed sums is strictly
smaller because the squared objective is less than four.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => Fin 5 → E

open QubitSettings.Five.Frame

private lemma transpose_exists (A : E →ₗ[ℝ] E) :
    ∃ B : E →ₗ[ℝ] E, ∀ u v, ⟪u, B v⟫ = ⟪A u, v⟫ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let B : E →ₗ[ℝ] E :=
    { toFun := fun v => ∑ j, ⟪A (b j), v⟫ • b j
      map_add' := by intros; simp [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [real_inner_smul_right, Finset.smul_sum, smul_smul] }
  refine ⟨B, fun u v => ?_⟩
  have h := congrArg (fun w => ⟪A w, v⟫) (b.sum_repr' u)
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left] at h
  simp only [B, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right]
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (b j) u, mul_comm]

private noncomputable def accel (A B T : E →ₗ[ℝ] E) (w d : ℝ) (u v : E) : E :=
  w • T u - d • u - B (v + (v - A u))

private lemma accel_identity {A B : E →ₗ[ℝ] E} (h : ∀ u v, ⟪u, B v⟫ = ⟪A u, v⟫)
    (T : E →ₗ[ℝ] E) (w d : ℝ) (u v : E) :
    ‖v‖ ^ 2 + ⟪u, accel A B T w d u v⟫ =
    ‖v - A u‖ ^ 2 + w * ⟪u, T u⟫ - d * ‖u‖ ^ 2 := by
  rw [accel, inner_sub_right, h, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_add_right,
    inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm (A u) v]
  ring

private lemma signed_accel (A B T : E →ₗ[ℝ] E) (w d : ℝ) (x y : V)
    (ε : Fin 5 → ℤˣ) :
    ∑ i, ε i • accel A B T w d (x i) (y i) =
      accel A B T w d (∑ i, ε i • x i) (∑ i, ε i • y i) := by
  simp only [accel, Units.smul_def, map_sum, map_zsmul, Finset.smul_sum,
    smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, map_sub, map_add,
    smul_comm (_ : ℤ) w, smul_comm (_ : ℤ) d]

private lemma sum_accel {x : V} (hn : ∀ i, x i ≠ 0) (y : V)
    {A B : E →ₗ[ℝ] E} (h : ∀ u v, ⟪u, B v⟫ = ⟪A u, v⟫)
    {T : E →ₗ[ℝ] E} (ht : Reconstructs x T) (w d : ℝ) :
    (∑ i, (‖y i‖ ^ 2 + ⟪x i, accel A B T w d (x i) (y i)⟫) / ‖x i‖) =
      (∑ i, ‖y i - A (x i)‖ ^ 2 / ‖x i‖) + w * 3 - d * normSum x := by
  have hq (i) : d * ‖x i‖ ^ 2 / ‖x i‖ = d * ‖x i‖ := by
    have hp := (norm_pos_iff.mpr (hn i)).ne'
    field_simp
  simp only [accel_identity h, sub_div, add_div, hq, mul_div_assoc, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, trace_eq ht, normSum]

/-- First-order velocities with fixed lengths and nonincreasing contact
evaluations factor through the given tuple. -/
theorem motion_factors {x : V} (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 5)
    (hn : ∀ i, x i ≠ 0) (hx : Submodule.span ℝ (Set.range x) = ⊤)
    (ht : normSum x ^ 2 < 4) (y : V) (hd : ∀ i, ⟪x i, y i⟫ = 0)
    (hc : ∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
      ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ ≤ 0) :
    ∃ A : E →ₗ[ℝ] E, ∀ i, y i = A (x i) := by
  obtain ⟨T, hT⟩ := inverse_exists hn hx
  let A := (synth x y).comp T
  refine ⟨A, ?_⟩
  by_contra h
  let w := ∑ i, ‖y i - A (x i)‖ ^ 2 / ‖x i‖
  have hw : 0 < w := energy_pos (w := fun i => y i - A (x i)) hn
    (fun h' => h fun i => sub_eq_zero.mp (h' i))
  obtain ⟨B, hB⟩ := transpose_exists A
  have hp : 0 < normSum x := Finset.sum_pos
    (fun i _ => norm_pos_iff.mpr (hn i)) Finset.univ_nonempty
  let d := (w * normSum x + 4 * w / normSum x) / 2
  have hgap : w * normSum x < 4 * w / normSum x := by
    rw [lt_div_iff₀ hp]
    nlinarith only [mul_lt_mul_of_pos_left ht hw]
  have hu : w * normSum x < d := by unfold d; linarith only [hgap]
  have hv : d * normSum x < 4 * w := by
    rw [← lt_div_iff₀ hp]
    unfold d
    linarith only [hgap]
  have hvary := variation hf hl hn y (fun i => accel A B T w d (x i) (y i)) hd hc
    (fun ε he => by
      rw [signed_accel, accel_identity hB, he]
      have hh := residual_bound hn hT y ε
      change ‖(∑ i, ε i • y i) - A (∑ i, ε i • x i)‖ ^ 2 ≤
        w * (normSum x - ⟪∑ i, ε i • x i, T (∑ i, ε i • x i)⟫) at hh
      linarith only [hh, hu])
  rw [sum_accel hn y hB hT] at hvary
  change w + w * 3 - d * normSum x ≤ 0 at hvary
  linarith only [hvary, hv]

/-- Strict decrease by one on all active signs would permit a small
uniform expansion. This excludes surjectivity in the dimension count. -/
theorem no_uniform_decrease {x : V} (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 5)
    (hn : ∀ i, x i ≠ 0) (y : V) (hd : ∀ i, ⟪x i, y i⟫ = 0)
    (hc : ∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
      ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ = -1) : False := by
  have hv := variation hf hl hn (fun _ => 0) (fun i => y i + (1/2 : ℝ) • x i)
    (by simp) (by simp) (fun ε he => by
      have hey := hc ε he
      simp only [Units.smul_def] at hey he ⊢
      simp only [smul_zero, Finset.sum_const_zero, norm_zero, smul_add,
        smul_comm (_ : ℤ) (1/2 : ℝ), Finset.sum_add_distrib, ← Finset.smul_sum,
        inner_add_right, hey, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      norm_num)
  refine (not_lt_of_ge hv) (Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty)
  simp only [norm_zero, inner_add_right, hd, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hp := norm_pos_iff.mpr (hn i)
  positivity

end QubitSettings.Five
