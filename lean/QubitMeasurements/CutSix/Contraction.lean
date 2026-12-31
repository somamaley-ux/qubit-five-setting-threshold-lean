import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.PosDef
import QubitMeasurements.CutSix.Sound
import QubitMeasurements.CutSix.Data0
import QubitMeasurements.CutSix.Data1
import QubitMeasurements.CutSix.Data2
import QubitMeasurements.CutSix.Data3
import QubitMeasurements.CutSix.Data4
import QubitMeasurements.CutSix.Data5
import QubitMeasurements.CutSix.Data6
import QubitMeasurements.CutSix.Data7
import QubitMeasurements.CutSix.Data8
import QubitMeasurements.CutSix.Data9
import QubitMeasurements.CutSix.Data10
import QubitMeasurements.CutSix.Data11
import QubitMeasurements.CutSix.Data12
import QubitMeasurements.CutSix.Data13
import QubitMeasurements.CutSix.Data14
import QubitMeasurements.CutSix.Data15

namespace CutSix

lemma mclaim_last : MClaim (mask 1688) := by
  have h0 : ∀ j < 1, MClaim (mask j) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact mclaim_zero
  have h1 : ∀ j < 105, MClaim (mask j) := by
    have := chunkOK_sound data0 1 data0_ok h0
    rwa [data0_length] at this
  have h2 : ∀ j < 211, MClaim (mask j) := by
    have := chunkOK_sound data1 105 data1_ok h1
    rwa [data1_length] at this
  have h3 : ∀ j < 317, MClaim (mask j) := by
    have := chunkOK_sound data2 211 data2_ok h2
    rwa [data2_length] at this
  have h4 : ∀ j < 418, MClaim (mask j) := by
    have := chunkOK_sound data3 317 data3_ok h3
    rwa [data3_length] at this
  have h5 : ∀ j < 519, MClaim (mask j) := by
    have := chunkOK_sound data4 418 data4_ok h4
    rwa [data4_length] at this
  have h6 : ∀ j < 624, MClaim (mask j) := by
    have := chunkOK_sound data5 519 data5_ok h5
    rwa [data5_length] at this
  have h7 : ∀ j < 724, MClaim (mask j) := by
    have := chunkOK_sound data6 624 data6_ok h6
    rwa [data6_length] at this
  have h8 : ∀ j < 827, MClaim (mask j) := by
    have := chunkOK_sound data7 724 data7_ok h7
    rwa [data7_length] at this
  have h9 : ∀ j < 933, MClaim (mask j) := by
    have := chunkOK_sound data8 827 data8_ok h8
    rwa [data8_length] at this
  have h10 : ∀ j < 1039, MClaim (mask j) := by
    have := chunkOK_sound data9 933 data9_ok h9
    rwa [data9_length] at this
  have h11 : ∀ j < 1150, MClaim (mask j) := by
    have := chunkOK_sound data10 1039 data10_ok h10
    rwa [data10_length] at this
  have h12 : ∀ j < 1260, MClaim (mask j) := by
    have := chunkOK_sound data11 1150 data11_ok h11
    rwa [data11_length] at this
  have h13 : ∀ j < 1368, MClaim (mask j) := by
    have := chunkOK_sound data12 1260 data12_ok h12
    rwa [data12_length] at this
  have h14 : ∀ j < 1478, MClaim (mask j) := by
    have := chunkOK_sound data13 1368 data13_ok h13
    rwa [data13_length] at this
  have h15 : ∀ j < 1590, MClaim (mask j) := by
    have := chunkOK_sound data14 1478 data14_ok h14
    rwa [data14_length] at this
  have h16 : ∀ j < 1689, MClaim (mask j) := by
    have := chunkOK_sound data15 1590 data15_ok h15
    rwa [data15_length] at this
  exact h16 1688 (by norm_num)

/-- **Dual form of the facet description of `CUT₆`.**  If all cuts of the weight matrix `W` are
nonnegative, then `W` pairs nonnegatively with every hypermetric `D`. -/
theorem pair_nonneg {W D : Fin 6 → Fin 6 → ℝ} (hD : Hyp D)
    (hW : ∀ S : Fin 6 → Bool, 0 ≤ cutVal S W) : 0 ≤ pair W D := by
  refine mclaim_last D W hD (fun m _ => hW _) fun m hm hT => ?_
  have h : ∀ m < 32, tb (mask 1688) m = true → m = 0 := by decide +kernel
  obtain rfl := h m hm hT
  unfold cutVal
  simp [cutSet]

/-- The rank-one sign matrix `ε εᵀ`. -/
def signMat (ε : Fin 6 → ℤˣ) (i j : Fin 6) : ℝ := ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)

lemma unit_sq (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- **`CUT₆` is described by the hypermetric inequalities.**  A symmetric matrix with unit diagonal
satisfying `bᵀ C b ≥ 1` for every integer vector `b` having a signed sum equal to `1` is a convex
combination of the sign matrices `ε εᵀ`. -/
theorem mem_convexHull_of_hypermetric {C : Fin 6 → Fin 6 → ℝ} (hdiag : ∀ i, C i i = 1)
    (hsymm : ∀ i j, C i j = C j i)
    (hC : ∀ b : Fin 6 → ℤ, (∃ ε : Fin 6 → ℤˣ, ∑ i, (ε i : ℤ) * b i = 1) →
      1 ≤ ∑ i, ∑ j, (b i : ℝ) * b j * C i j) :
    C ∈ convexHull ℝ (Set.range signMat) := by
  by_contra hnot
  have hcl : IsClosed (convexHull ℝ (Set.range signMat)) :=
    (Set.finite_range signMat).isClosed_convexHull ℝ
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hnot
  -- `f` is given by a weight matrix `w`
  set w : Fin 6 → Fin 6 → ℝ := fun i j => f (Pi.single i (Pi.single j 1)) with hw
  have hfw : ∀ A : Fin 6 → Fin 6 → ℝ, f A = ∑ i, ∑ j, w i j * A i j := by
    intro A
    have hA : A = ∑ i, ∑ j, A i j • (Pi.single i (Pi.single j (1 : ℝ)) : Fin 6 → Fin 6 → ℝ) := by
      funext k l
      simp [Finset.sum_apply, Pi.single_apply, ite_apply]
    conv_lhs => rw [hA]
    simp only [map_sum, map_smul, smul_eq_mul, hw]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- a maximising sign vector
  obtain ⟨ε, -, hε⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6 → ℤˣ))
    (fun ε => f (signMat ε)) Finset.univ_nonempty
  have hlt : f (signMat ε) < f C := (hf1 _ (subset_convexHull ℝ _ ⟨ε, rfl⟩)).trans hf2
  -- switch by `ε`
  have key := pair_nonneg (W := fun i j => w i j * signMat ε i j)
    (D := fun i j => 1 - signMat ε i j * C i j) ?_ ?_
  · have : pair (fun i j => w i j * signMat ε i j) (fun i j => 1 - signMat ε i j * C i j)
        = f (signMat ε) - f C := by
      rw [hfw, hfw]
      unfold pair
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 : signMat ε i j * signMat ε i j = 1 := by
        unfold signMat
        linear_combination ((ε j : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * unit_sq (ε i) + unit_sq (ε j)
      linear_combination -(w i j * C i j) * h1
    rw [this] at key
    linarith
  · refine ⟨fun i => ?_, fun i j => ?_, fun b hb => ?_⟩
    · simp only [signMat, unit_sq, hdiag]; norm_num
    · simp only [signMat, hsymm i j]; ring
    · have h1 := hC (fun i => (ε i : ℤ) * b i) ⟨ε, by
        rw [← hb]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc]
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]⟩
      have h2 : ∑ i, ∑ j, (b i : ℝ) * b j * (1 - signMat ε i j * C i j)
          = (∑ i, (b i : ℝ)) * (∑ j, (b j : ℝ))
            - ∑ i, ∑ j, (((ε i : ℤ) * b i : ℤ) : ℝ) * (((ε j : ℤ) * b j : ℤ) : ℝ) * C i j := by
        rw [Finset.sum_mul_sum]
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold signMat
        push_cast; ring
      have h3 : (∑ i, (b i : ℝ)) = 1 := by exact_mod_cast hb
      rw [h2, h3]
      linarith
  · intro S
    have h1 := hε (fun i => if S i then -ε i else ε i) (Finset.mem_univ _)
    have h2 : f (signMat ε) - f (signMat fun i => if S i then -ε i else ε i)
        = 2 * cutVal S (fun i j => w i j * signMat ε i j) := by
      rw [hfw, hfw]
      unfold cutVal
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold signMat
      cases h : S i <;> cases h' : S j <;> simp [h, h'] <;> ring
    linarith

/-- **The `2/3`-contraction of the elliptope**:
`⅓ I + ⅔ X ∈ CUT₆` for every `6 × 6` correlation matrix `X`. -/
theorem contraction_mem_cut {X : Matrix (Fin 6) (Fin 6) ℝ} (hX : X.PosSemidef)
    (hd : ∀ i, X i i = 1) :
    (1 / 3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + (2 / 3 : ℝ) • X
      ∈ convexHull ℝ (Set.range fun ε : Fin 6 → ℤˣ =>
        Matrix.of fun i j => ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
  have hs : ∀ i j, X i j = X j i := fun i j => by
    have := hX.isHermitian.apply i j
    simpa using this.symm
  refine mem_convexHull_of_hypermetric (C := fun i j =>
    ((1 / 3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + (2 / 3 : ℝ) • X) i j) ?_ ?_ ?_
  · intro i
    simp [hd i]; norm_num
  · intro i j
    simp [hs i j, Matrix.one_apply, eq_comm]
  · rintro b ⟨ε, hε⟩
    have hexp : ∑ i, ∑ j, (b i : ℝ) * b j *
        ((1 / 3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + (2 / 3 : ℝ) • X) i j
        = 1 / 3 * ((∑ i, b i ^ 2 : ℤ) : ℝ) + 2 / 3 * ∑ i, ∑ j, (b i : ℝ) * b j * X i j := by
      have h1 : ((∑ i, b i ^ 2 : ℤ) : ℝ)
          = ∑ i, ∑ j, (b i : ℝ) * b j * (1 : Matrix (Fin 6) (Fin 6) ℝ) i j := by
        simp [Matrix.one_apply, sq]
      rw [h1]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp]
    have hpsd : 0 ≤ ∑ i, ∑ j, (b i : ℝ) * b j * X i j := by
      have := hX.dotProduct_mulVec_nonneg (fun i => (b i : ℝ))
      refine le_trans this (le_of_eq ?_)
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp; ring
    -- `‖b‖²` is odd, so it is `1` or at least `3`
    have hodd : (∑ i, b i ^ 2) % 2 = 1 := by
      have h1 : (∑ i, b i ^ 2 - ∑ i, (ε i : ℤ) * b i) % 2 = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun i _ => ?_)
        rcases Int.units_eq_one_or (ε i) with h | h
        · have := Int.even_mul_pred_self (b i)
          rw [h]; convert this.two_dvd using 1; push_cast; ring
        · have := Int.even_mul_succ_self (b i)
          rw [h]; convert this.two_dvd using 1; push_cast; ring
      omega
    have hnn : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases (by omega : ∑ i, b i ^ 2 = 1 ∨ 3 ≤ ∑ i, b i ^ 2) with h1 | h3
    · -- `b = ± eᵢ`
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        simp [hcon] at h1
      have hothers : ∀ j, j ≠ i → b j = 0 := by
        intro j hj
        by_contra hj0
        have h2 : b i ^ 2 + b j ^ 2 ≤ ∑ i, b i ^ 2 := by
          rw [← Finset.sum_pair (f := fun k => b k ^ 2) (Ne.symm hj)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun k _ _ => sq_nonneg _
        have := pow_pos (abs_pos.2 hi) 2
        have := pow_pos (abs_pos.2 hj0) 2
        simp only [sq_abs] at *
        omega
      have hbi : b i ^ 2 = 1 := by
        have := Finset.sum_eq_single (s := Finset.univ) (f := fun k => b k ^ 2) i
          (fun j _ hj => by simp [hothers j hj]) (by simp)
        rw [← this, h1]
      have hX1 : ∑ k, ∑ j, (b k : ℝ) * b j * X k j = 1 := by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [hothers j hj]) (by simp),
          Finset.sum_eq_single i (fun j _ hj => by simp [hothers j hj]) (by simp), hd i, mul_one,
          ← sq]
        exact_mod_cast hbi
      rw [hX1, h1]; norm_num
    · have : (3 : ℝ) ≤ ((∑ i, b i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h3
      linarith

end CutSix

