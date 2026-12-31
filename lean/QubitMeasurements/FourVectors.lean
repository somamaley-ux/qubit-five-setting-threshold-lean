/-
# The sharp constant `13/4` for four vectors in `ℝ³`

Main results:
* `FourVec.sharp`: `4 * Lsum x ^ 2 ≤ 13 * Mmax x ^ 2` for every quadruple `x` of vectors in `ℝ³`.
* `FourVec.sharp_of_dep`: the same for four linearly dependent vectors in an arbitrary real inner
  product space.
* `FourVec.isGreatest_sq`: the maximum of `(∑ᵢ ‖xᵢ‖)²` subject to `‖∑ᵢ εᵢxᵢ‖ ≤ 1` for all sign
  patterns `ε` is `13/4`.
* `FourVec.isGreatest_Lsum`: the equivalent unsquared form `max {L(x) : M(x) ≤ 1} = √13/2`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open Finset
open scoped RealInnerProductSpace

namespace FourVec

/-! ### Definitions -/

/-- The set `ℰ = {-1,1}^4` of sign patterns, as a predicate on `Fin 4 → ℝ`. -/
def IsSign (e : Fin 4 → ℝ) : Prop := ∀ i, e i = 1 ∨ e i = -1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `L(x) = ∑ᵢ ‖xᵢ‖`. -/
def Lsum (x : Fin 4 → E) : ℝ := ∑ i, ‖x i‖

/-- The sixteen sign patterns as a `Finset`. -/
noncomputable def signs : Finset (Fin 4 → ℝ) := Fintype.piFinset fun _ => ({1, -1} : Finset ℝ)

lemma mem_signs {e : Fin 4 → ℝ} : e ∈ signs ↔ IsSign e := by
  simp [signs, Fintype.mem_piFinset, IsSign]

lemma signs_nonempty : signs.Nonempty := ⟨fun _ => 1, mem_signs.2 fun _ => Or.inl rfl⟩

/-- `M(x) = maxₑ ‖∑ᵢ εᵢ xᵢ‖`, the maximum over the sixteen sign patterns. -/
noncomputable def Mmax (x : Fin 4 → E) : ℝ :=
  signs.sup' signs_nonempty fun e => ‖∑ i, e i • x i‖

/-! ### `Mmax` is the maximum over sign patterns -/

lemma le_Mmax (x : Fin 4 → E) {e : Fin 4 → ℝ} (he : IsSign e) :
    ‖∑ i, e i • x i‖ ≤ Mmax x :=
  Finset.le_sup' (fun e : Fin 4 → ℝ => ‖∑ i, e i • x i‖) (mem_signs.2 he)

lemma Mmax_le {x : Fin 4 → E} {b : ℝ}
    (h : ∀ e : Fin 4 → ℝ, IsSign e → ‖∑ i, e i • x i‖ ≤ b) : Mmax x ≤ b :=
  Finset.sup'_le _ _ fun e he => h e (mem_signs.1 he)

lemma Mmax_nonneg (x : Fin 4 → E) : 0 ≤ Mmax x :=
  le_trans (norm_nonneg _) (le_Mmax x (e := fun _ => 1) fun _ => Or.inl rfl)

/-- `Mmax x` is attained: it is the norm of the signed sum of some sign pattern.  Together
with `le_Mmax` this says that `Mmax` is the maximum, not just a bound. -/
lemma exists_Mmax (x : Fin 4 → E) :
    ∃ e : Fin 4 → ℝ, IsSign e ∧ ‖∑ i, e i • x i‖ = Mmax x := by
  obtain ⟨e, he, hval⟩ :=
    Finset.exists_mem_eq_sup' signs_nonempty fun e : Fin 4 → ℝ => ‖∑ i, e i • x i‖
  exact ⟨e, mem_signs.1 he, hval.symm⟩

/-! ### From vectors to Gram data -/

/-- Expansion of the squared norm of a linear combination. -/
lemma norm_sum_sq (a : Fin 4 → ℝ) (x : Fin 4 → E) :
    ‖∑ i, a i • x i‖ ^ 2 = ∑ i, ∑ j, a i * a j * ⟪x i, x j⟫ := by
  have h : ∀ i : Fin 4, ⟪a i • x i, ∑ j, a j • x j⟫ = ∑ j, a i * a j * ⟪x i, x j⟫ := by
    intro i
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun i _ => h i

/-- The squared norm of a linear combination in terms of the four norms and the
six pairwise inner products. -/
lemma norm_sum_sq' (a : Fin 4 → ℝ) (x : Fin 4 → E) :
    ‖∑ i, a i • x i‖ ^ 2 =
      a 0 ^ 2 * ‖x 0‖ ^ 2 + a 1 ^ 2 * ‖x 1‖ ^ 2 + a 2 ^ 2 * ‖x 2‖ ^ 2 + a 3 ^ 2 * ‖x 3‖ ^ 2
      + 2 * (a 0 * a 1 * ⟪x 0, x 1⟫ + a 0 * a 2 * ⟪x 0, x 2⟫ + a 0 * a 3 * ⟪x 0, x 3⟫
             + a 1 * a 2 * ⟪x 1, x 2⟫ + a 1 * a 3 * ⟪x 1, x 3⟫
             + a 2 * a 3 * ⟪x 2, x 3⟫) := by
  rw [norm_sum_sq]
  simp only [Fin.sum_univ_four]
  rw [real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 3),
      real_inner_comm (x 1) (x 2), real_inner_comm (x 1) (x 3), real_inner_comm (x 2) (x 3),
      real_inner_self_eq_norm_sq (x 0), real_inner_self_eq_norm_sq (x 1),
      real_inner_self_eq_norm_sq (x 2), real_inner_self_eq_norm_sq (x 3)]
  ring

lemma sq_eq_one_of_isSign {e : Fin 4 → ℝ} (he : IsSign e) (i : Fin 4) : e i ^ 2 = 1 := by
  rcases he i with h | h <;> rw [h] <;> norm_num

/-- The squared norm of a signed sum: the diagonal contributes `∑ ‖xᵢ‖²`. -/
lemma norm_sum_sq_sign {x : Fin 4 → E} {e : Fin 4 → ℝ} (he : IsSign e) :
    ‖∑ i, e i • x i‖ ^ 2 =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2
      + 2 * (e 0 * e 1 * ⟪x 0, x 1⟫ + e 0 * e 2 * ⟪x 0, x 2⟫ + e 0 * e 3 * ⟪x 0, x 3⟫
             + e 1 * e 2 * ⟪x 1, x 2⟫ + e 1 * e 3 * ⟪x 1, x 3⟫
             + e 2 * e 3 * ⟪x 2, x 3⟫) := by
  rw [norm_sum_sq', sq_eq_one_of_isSign he 0, sq_eq_one_of_isSign he 1,
    sq_eq_one_of_isSign he 2, sq_eq_one_of_isSign he 3]
  ring


/-! ### Elementary scalar inequalities -/

/-- Cauchy–Schwarz in Engel form, two terms. -/
private lemma engel2 {x y p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (x + y) ^ 2 / (p + q) ≤ x ^ 2 / p + y ^ 2 / q := by
  rw [← sub_nonneg]
  have h : x ^ 2 / p + y ^ 2 / q - (x + y) ^ 2 / (p + q)
      = (x * q - y * p) ^ 2 / (p * q * (p + q)) := by
    field_simp
    ring
  rw [h]
  positivity

/-- Cauchy–Schwarz in Engel form, three terms. -/
private lemma engel3 {a b c u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (a + b + c) ^ 2 / (u + v + w) ≤ a ^ 2 / u + b ^ 2 / v + c ^ 2 / w := by
  have h1 : (a + b + c) ^ 2 / (u + v + w) ≤ (a + b) ^ 2 / (u + v) + c ^ 2 / w :=
    engel2 (by positivity) hw
  have h2 : (a + b) ^ 2 / (u + v) ≤ a ^ 2 / u + b ^ 2 / v := engel2 hu hv
  linarith

/-- Cauchy–Schwarz in Engel form, four terms. -/
private lemma engel4 {a b c d p q r t : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ht : 0 < t) :
    (a + b + c + d) ^ 2 / (p + q + r + t) ≤ a ^ 2 / p + b ^ 2 / q + c ^ 2 / r + d ^ 2 / t := by
  have e1 : (a + b + c + d) ^ 2 / (p + q + r + t)
      = ((a + b) + (c + d)) ^ 2 / ((p + q) + (r + t)) := by
    congr 1 <;> ring
  have h1 : ((a + b) + (c + d)) ^ 2 / ((p + q) + (r + t))
      ≤ (a + b) ^ 2 / (p + q) + (c + d) ^ 2 / (r + t) :=
    engel2 (by positivity) (by positivity)
  have h2 : (a + b) ^ 2 / (p + q) ≤ a ^ 2 / p + b ^ 2 / q := engel2 hp hq
  have h3 : (c + d) ^ 2 / (r + t) ≤ c ^ 2 / r + d ^ 2 / t := engel2 hr ht
  rw [e1]
  linarith

/-- Weighted Cauchy–Schwarz, four terms. -/
private lemma wcs4 {l0 l1 l2 l3 u0 u1 u2 u3 : ℝ}
    (h0 : 0 < u0) (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3) :
    (l0 + l1 + l2 + l3) ^ 2
      ≤ (u0 * l0 ^ 2 + u1 * l1 ^ 2 + u2 * l2 ^ 2 + u3 * l3 ^ 2)
        * (1 / u0 + 1 / u1 + 1 / u2 + 1 / u3) := by
  have hE := engel4 (a := l0) (b := l1) (c := l2) (d := l3)
    (p := 1 / u0) (q := 1 / u1) (r := 1 / u2) (t := 1 / u3)
    (by positivity) (by positivity) (by positivity) (by positivity)
  rw [div_le_iff₀ (by positivity)] at hE
  refine hE.trans (le_of_eq ?_)
  congr 1
  field_simp

/-- `(a+b+c)² ≤ 3(a²+b²+c²)` applied to a quadruple with a vanishing entry. -/
private lemma degen {l0 l1 l2 l3 : ℝ} (h : l0 = 0 ∨ l1 = 0 ∨ l2 = 0 ∨ l3 = 0) :
    (l0 + l1 + l2 + l3) ^ 2 ≤ 3 * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2) := by
  rcases h with h | h | h | h
  · rw [h]; nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l1 - l3), sq_nonneg (l2 - l3)]
  · rw [h]; nlinarith [sq_nonneg (l0 - l2), sq_nonneg (l0 - l3), sq_nonneg (l2 - l3)]
  · rw [h]; nlinarith [sq_nonneg (l0 - l1), sq_nonneg (l0 - l3), sq_nonneg (l1 - l3)]
  · rw [h]; nlinarith [sq_nonneg (l0 - l1), sq_nonneg (l0 - l2), sq_nonneg (l1 - l2)]

/-! ### The scalar inequality with constant `13/4` -/

/-- Source Lemma 6.2: `∑ᵢ P/(P + cᵢ²) ≤ 13/4`, in the form used below. -/
private lemma scalar_13_4 {c0 c1 c2 c3 P : ℝ}
    (hPdef : P = c0 * c1 + c0 * c2 + c1 * c2) (hP : 0 < P) :
    4 * P * (1 / (P + c0 ^ 2) + 1 / (P + c1 ^ 2) + 1 / (P + c2 ^ 2) + 1 / (P + c3 ^ 2))
      ≤ 13 := by
  have hu0 : 0 < P + c0 ^ 2 := by positivity
  have hu1 : 0 < P + c1 ^ 2 := by positivity
  have hu2 : 0 < P + c2 ^ 2 := by positivity
  have hu3 : 0 < P + c3 ^ 2 := by positivity
  have hden : 0 < (P + c0 ^ 2) + (P + c1 ^ 2) + (P + c2 ^ 2) := by positivity
  -- Engel form for the first three terms
  have hE : (c0 + c1 + c2) ^ 2 / ((P + c0 ^ 2) + (P + c1 ^ 2) + (P + c2 ^ 2))
      ≤ c0 ^ 2 / (P + c0 ^ 2) + c1 ^ 2 / (P + c1 ^ 2) + c2 ^ 2 / (P + c2 ^ 2) :=
    engel3 hu0 hu1 hu2
  -- `q ≥ P` gives `3/4 ≤ (q+2P)/(q+3P)`
  have hqP : P ≤ c0 ^ 2 + c1 ^ 2 + c2 ^ 2 := by
    nlinarith [sq_nonneg (c0 - c1), sq_nonneg (c0 - c2), sq_nonneg (c1 - c2)]
  have h34 : (3 : ℝ) / 4
      ≤ (c0 + c1 + c2) ^ 2 / ((P + c0 ^ 2) + (P + c1 ^ 2) + (P + c2 ^ 2)) := by
    rw [le_div_iff₀ hden]
    nlinarith [hqP]
  have h4 : 0 ≤ c3 ^ 2 / (P + c3 ^ 2) := by positivity
  have hsum : (3 : ℝ) / 4 ≤ c0 ^ 2 / (P + c0 ^ 2) + c1 ^ 2 / (P + c1 ^ 2)
      + c2 ^ 2 / (P + c2 ^ 2) + c3 ^ 2 / (P + c3 ^ 2) := by linarith
  have e0 : 4 * P * (1 / (P + c0 ^ 2)) = 4 - 4 * (c0 ^ 2 / (P + c0 ^ 2)) := by
    field_simp
    ring
  have e1 : 4 * P * (1 / (P + c1 ^ 2)) = 4 - 4 * (c1 ^ 2 / (P + c1 ^ 2)) := by
    field_simp
    ring
  have e2 : 4 * P * (1 / (P + c2 ^ 2)) = 4 - 4 * (c2 ^ 2 / (P + c2 ^ 2)) := by
    field_simp
    ring
  have e3 : 4 * P * (1 / (P + c3 ^ 2)) = 4 - 4 * (c3 ^ 2 / (P + c3 ^ 2)) := by
    field_simp
    ring
  have expand : 4 * P * (1 / (P + c0 ^ 2) + 1 / (P + c1 ^ 2) + 1 / (P + c2 ^ 2)
      + 1 / (P + c3 ^ 2))
      = 4 * P * (1 / (P + c0 ^ 2)) + 4 * P * (1 / (P + c1 ^ 2))
        + 4 * P * (1 / (P + c2 ^ 2)) + 4 * P * (1 / (P + c3 ^ 2)) := by ring
  rw [expand, e0, e1, e2, e3]
  linarith

/-! ### The scalar core -/

/-- The algebraic heart of the proof.  `l i` are the norms, `c i` the coefficients of a
linear dependence, `gij` the pairwise inner products; `hrel` is the squared dependence
and `hb` the bound on all signed sums. -/
lemma core_scalar {l0 l1 l2 l3 c0 c1 c2 c3 g01 g02 g03 g12 g13 g23 b : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hm0 : c3 ≤ c0) (hm1 : c3 ≤ c1) (hm2 : c3 ≤ c2)
    (hP : 0 < c0 * c1 + c0 * c2 + c1 * c2)
    (hrel : c0 ^ 2 * l0 ^ 2 + c1 ^ 2 * l1 ^ 2 + c2 ^ 2 * l2 ^ 2 + c3 ^ 2 * l3 ^ 2
      + 2 * (c0 * c1 * g01 + c0 * c2 * g02 + c0 * c3 * g03 + c1 * c2 * g12
             + c1 * c3 * g13 + c2 * c3 * g23) = 0)
    (hb : ∀ e0 e1 e2 e3 : ℝ, (e0 = 1 ∨ e0 = -1) → (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
      (e3 = 1 ∨ e3 = -1) →
      l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2
      + 2 * (e0 * e1 * g01 + e0 * e2 * g02 + e0 * e3 * g03 + e1 * e2 * g12
             + e1 * e3 * g13 + e2 * e3 * g23) ≤ b ^ 2) :
    4 * (l0 + l1 + l2 + l3) ^ 2 ≤ 13 * b ^ 2 := by
  have sgn1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have sgnm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  -- the six pattern bounds
  have hS0 := hb (-1) 1 1 1 sgnm sgn1 sgn1 sgn1
  have hS1 := hb 1 (-1) 1 1 sgn1 sgnm sgn1 sgn1
  have hS2 := hb 1 1 (-1) 1 sgn1 sgn1 sgnm sgn1
  have hT0 := hb 1 1 (-1) (-1) sgn1 sgn1 sgnm sgnm
  have hT1 := hb 1 (-1) 1 (-1) sgn1 sgnm sgn1 sgnm
  have hT2 := hb 1 (-1) (-1) 1 sgn1 sgnm sgnm sgn1
  -- the six weights are nonnegative
  have hW0 : 0 ≤ (c0 - c3) * (c1 + c2) := mul_nonneg (by linarith) (by linarith)
  have hW1 : 0 ≤ (c1 - c3) * (c0 + c2) := mul_nonneg (by linarith) (by linarith)
  have hW2 : 0 ≤ (c2 - c3) * (c0 + c1) := mul_nonneg (by linarith) (by linarith)
  have hV0 : 0 ≤ (c0 + c1) * (c2 + c3) := mul_nonneg (by linarith) (by linarith)
  have hV1 : 0 ≤ (c0 + c2) * (c1 + c3) := mul_nonneg (by linarith) (by linarith)
  have hV2 : 0 ≤ (c0 + c3) * (c1 + c2) := mul_nonneg (by linarith) (by linarith)
  -- key second-moment bound, cleared of denominators
  have hkey : (c0 * c1 + c0 * c2 + c1 * c2) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
      + (c0 ^ 2 * l0 ^ 2 + c1 ^ 2 * l1 ^ 2 + c2 ^ 2 * l2 ^ 2 + c3 ^ 2 * l3 ^ 2)
      ≤ (c0 * c1 + c0 * c2 + c1 * c2) * b ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hS0 hW0, mul_le_mul_of_nonneg_left hS1 hW1,
      mul_le_mul_of_nonneg_left hS2 hW2, mul_le_mul_of_nonneg_left hT0 hV0,
      mul_le_mul_of_nonneg_left hT1 hV1, mul_le_mul_of_nonneg_left hT2 hV2]
  -- Cauchy–Schwarz and the scalar `13/4` bound
  have hu0 : 0 < (c0 * c1 + c0 * c2 + c1 * c2) + c0 ^ 2 := by positivity
  have hu1 : 0 < (c0 * c1 + c0 * c2 + c1 * c2) + c1 ^ 2 := by positivity
  have hu2 : 0 < (c0 * c1 + c0 * c2 + c1 * c2) + c2 ^ 2 := by positivity
  have hu3 : 0 < (c0 * c1 + c0 * c2 + c1 * c2) + c3 ^ 2 := by positivity
  have hcs := wcs4 (l0 := l0) (l1 := l1) (l2 := l2) (l3 := l3) hu0 hu1 hu2 hu3
  have hscal := scalar_13_4 (c3 := c3) (P := c0 * c1 + c0 * c2 + c1 * c2) rfl hP
  set P := c0 * c1 + c0 * c2 + c1 * c2 with hPdef
  set T := 1 / (P + c0 ^ 2) + 1 / (P + c1 ^ 2) + 1 / (P + c2 ^ 2) + 1 / (P + c3 ^ 2) with hTdef
  have hTpos : 0 < T := by rw [hTdef]; positivity
  have hQA : 0 ≤ P * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
      + (c0 ^ 2 * l0 ^ 2 + c1 ^ 2 * l1 ^ 2 + c2 ^ 2 * l2 ^ 2 + c3 ^ 2 * l3 ^ 2) := by
    have : 0 < P := hP
    positivity
  -- `∑ uᵢ lᵢ² = P Q + A`
  have hUL : (P + c0 ^ 2) * l0 ^ 2 + (P + c1 ^ 2) * l1 ^ 2 + (P + c2 ^ 2) * l2 ^ 2
      + (P + c3 ^ 2) * l3 ^ 2
      = P * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
        + (c0 ^ 2 * l0 ^ 2 + c1 ^ 2 * l1 ^ 2 + c2 ^ 2 * l2 ^ 2 + c3 ^ 2 * l3 ^ 2) := by ring
  rw [hUL] at hcs
  -- assemble:  4 P L² ≤ 4 P (PQ+A) T = (PQ+A)(4 P T) ≤ 13 (PQ+A) ≤ 13 P b²
  have step1 : 4 * P * (l0 + l1 + l2 + l3) ^ 2
      ≤ 4 * P * ((P * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
        + (c0 ^ 2 * l0 ^ 2 + c1 ^ 2 * l1 ^ 2 + c2 ^ 2 * l2 ^ 2 + c3 ^ 2 * l3 ^ 2)) * T) := by
    have h4P : 0 < 4 * P := by linarith
    exact mul_le_mul_of_nonneg_left hcs h4P.le
  have step2 : 4 * P * ((P * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
      + (c0 ^ 2 * l0 ^ 2 + c1 ^ 2 * l1 ^ 2 + c2 ^ 2 * l2 ^ 2 + c3 ^ 2 * l3 ^ 2)) * T)
      ≤ 13 * (P * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
        + (c0 ^ 2 * l0 ^ 2 + c1 ^ 2 * l1 ^ 2 + c2 ^ 2 * l2 ^ 2 + c3 ^ 2 * l3 ^ 2)) := by
    have h := mul_le_mul_of_nonneg_left hscal hQA
    linarith [h]
  have step3 : 13 * (P * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
      + (c0 ^ 2 * l0 ^ 2 + c1 ^ 2 * l1 ^ 2 + c2 ^ 2 * l2 ^ 2 + c3 ^ 2 * l3 ^ 2))
      ≤ 13 * (P * b ^ 2) := by linarith [hkey]
  have hfinal : P * (4 * (l0 + l1 + l2 + l3) ^ 2) ≤ P * (13 * b ^ 2) := by
    linarith [step1, step2, step3]
  exact le_of_mul_le_mul_left hfinal hP


/-! ### The vector core -/

/-- Every signed-sum bound, transported to Gram form. -/
lemma master {x : Fin 4 → E} {b : ℝ}
    (hb : ∀ e : Fin 4 → ℝ, IsSign e → ‖∑ i, e i • x i‖ ≤ b)
    (e0 e1 e2 e3 : ℝ) (h0 : e0 = 1 ∨ e0 = -1) (h1 : e1 = 1 ∨ e1 = -1)
    (h2 : e2 = 1 ∨ e2 = -1) (h3 : e3 = 1 ∨ e3 = -1) :
    ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2
      + 2 * (e0 * e1 * ⟪x 0, x 1⟫ + e0 * e2 * ⟪x 0, x 2⟫ + e0 * e3 * ⟪x 0, x 3⟫
             + e1 * e2 * ⟪x 1, x 2⟫ + e1 * e3 * ⟪x 1, x 3⟫ + e2 * e3 * ⟪x 2, x 3⟫)
      ≤ b ^ 2 := by
  have he : IsSign ![e0, e1, e2, e3] := by
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have hle := hb _ he
  have hnn := norm_nonneg (∑ i, (![e0, e1, e2, e3] : Fin 4 → ℝ) i • x i)
  have hsq : ‖∑ i, (![e0, e1, e2, e3] : Fin 4 → ℝ) i • x i‖ ^ 2 ≤ b ^ 2 := by nlinarith
  rw [norm_sum_sq_sign he] at hsq
  simpa using hsq

/-- Source Corollary 4.3: `Q(x) ≤ b²`, by averaging four sign patterns. -/
lemma sum_sq_le {x : Fin 4 → E} {b : ℝ}
    (hb : ∀ e : Fin 4 → ℝ, IsSign e → ‖∑ i, e i • x i‖ ≤ b) :
    ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 ≤ b ^ 2 := by
  have s1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have sm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have a1 := master hb 1 1 1 1 s1 s1 s1 s1
  have a2 := master hb 1 1 (-1) (-1) s1 s1 sm sm
  have a3 := master hb 1 (-1) 1 (-1) s1 sm s1 sm
  have a4 := master hb 1 (-1) (-1) 1 s1 sm sm s1
  linarith

/-- The core inequality in vector form; index `3` carries the minimal coefficient. -/
lemma core_vec {x : Fin 4 → E} {c : Fin 4 → ℝ} {b : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hmin : ∀ i, c 3 ≤ c i)
    (hP : 0 < c 0 * c 1 + c 0 * c 2 + c 1 * c 2)
    (hrel : ∑ i, c i • x i = 0)
    (hb : ∀ e : Fin 4 → ℝ, IsSign e → ‖∑ i, e i • x i‖ ≤ b) :
    4 * (∑ i, ‖x i‖) ^ 2 ≤ 13 * b ^ 2 := by
  have hrel' := norm_sum_sq' c x
  rw [hrel, norm_zero] at hrel'
  simp only [Fin.sum_univ_four]
  refine core_scalar (l0 := ‖x 0‖) (l1 := ‖x 1‖) (l2 := ‖x 2‖) (l3 := ‖x 3‖)
    (c0 := c 0) (c1 := c 1) (c2 := c 2) (c3 := c 3)
    (g01 := ⟪x 0, x 1⟫) (g02 := ⟪x 0, x 2⟫) (g03 := ⟪x 0, x 3⟫)
    (g12 := ⟪x 1, x 2⟫) (g13 := ⟪x 1, x 3⟫) (g23 := ⟪x 2, x 3⟫)
    (hc 0) (hc 1) (hc 2) (hc 3) (hmin 0) (hmin 1) (hmin 2) hP ?_ ?_
  · linarith [hrel']
  · intro e0 e1 e2 e3 h0 h1 h2 h3
    exact master hb e0 e1 e2 e3 h0 h1 h2 h3

/-! ### Relabelling and sign flips -/

/-- `sgn' t = 1` if `t ≥ 0` and `-1` otherwise. -/
private noncomputable def sgn' (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

private lemma isSign_sgn' (f : Fin 4 → ℝ) : IsSign fun i => sgn' (f i) := by
  intro i
  by_cases h : 0 ≤ f i <;> simp [sgn', h]

private lemma abs_mul_sgn' (t : ℝ) : |t| * sgn' t = t := by
  by_cases h : 0 ≤ t
  · simp [sgn', h, abs_of_nonneg h]
  · rw [sgn', if_neg h, abs_of_neg (not_le.1 h)]
    ring

lemma flip_relabel_bound {x : Fin 4 → E} {b : ℝ} (σ : Equiv.Perm (Fin 4)) {s : Fin 4 → ℝ}
    (hs : IsSign s) (hb : ∀ e : Fin 4 → ℝ, IsSign e → ‖∑ i, e i • x i‖ ≤ b) :
    ∀ e : Fin 4 → ℝ, IsSign e → ‖∑ i, e i • (s i • x (σ i))‖ ≤ b := by
  intro e he
  have h1 : ∑ i, e i • (s i • x (σ i)) = ∑ j, (e (σ.symm j) * s (σ.symm j)) • x j := by
    rw [← Equiv.sum_comp σ fun j => (e (σ.symm j) * s (σ.symm j)) • x j]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_smul]
  rw [h1]
  refine hb _ fun i => ?_
  rcases he (σ.symm i) with h | h <;> rcases hs (σ.symm i) with h' | h' <;>
    simp [h, h']

lemma flip_relabel_Lsum (x : Fin 4 → E) (σ : Equiv.Perm (Fin 4)) {s : Fin 4 → ℝ}
    (hs : IsSign s) : ∑ i, ‖s i • x (σ i)‖ = ∑ i, ‖x i‖ := by
  have h : ∀ i, ‖s i • x (σ i)‖ = ‖x (σ i)‖ := by
    intro i
    rw [norm_smul]
    rcases hs i with h | h <;> simp [h]
  simp only [h]
  exact Equiv.sum_comp σ fun j => ‖x j‖

/-- Positivity of `P`. -/
private lemma P_pos {c : Fin 4 → ℝ} (hc : ∀ i, 0 ≤ c i) (hmin : ∀ i, c 3 ≤ c i)
    {i j : Fin 4} (hij : i ≠ j) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    0 < c 0 * c 1 + c 0 * c 2 + c 1 * c 2 := by
  have hip : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm hi)
  have hjp : 0 < c j := lt_of_le_of_ne (hc j) (Ne.symm hj)
  by_cases h3 : c 3 = 0
  · have hi3 : i ≠ 3 := by
      intro h
      rw [h, h3] at hip
      exact lt_irrefl 0 hip
    have hj3 : j ≠ 3 := by
      intro h
      rw [h, h3] at hjp
      exact lt_irrefl 0 hjp
    have h012 : ∀ k : Fin 4, k ≠ 3 → k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases h012 i hi3 with rfl | rfl | rfl <;> rcases h012 j hj3 with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | nlinarith [mul_pos hip hjp, mul_nonneg (hc 0) (hc 1), mul_nonneg (hc 0) (hc 2),
            mul_nonneg (hc 1) (hc 2)]
  · have h3p : 0 < c 3 := lt_of_le_of_ne (hc 3) (Ne.symm h3)
    nlinarith [mul_pos (lt_of_lt_of_le h3p (hmin 0)) (lt_of_lt_of_le h3p (hmin 1)),
      mul_pos (lt_of_lt_of_le h3p (hmin 0)) (lt_of_lt_of_le h3p (hmin 2)),
      mul_pos (lt_of_lt_of_le h3p (hmin 1)) (lt_of_lt_of_le h3p (hmin 2))]

/-! ### The sharp inequality -/

/-- **Source Theorem 1.4 / Remark 8.3.**  For four linearly dependent vectors in a real
inner product space, `4 L² ≤ 13 b²` for every bound `b` on the signed sums. -/
theorem sharp_of_dep {x : Fin 4 → E} (hdep : ¬ LinearIndependent ℝ x) {b : ℝ}
    (hb : ∀ e : Fin 4 → ℝ, IsSign e → ‖∑ i, e i • x i‖ ≤ b) :
    4 * (∑ i, ‖x i‖) ^ 2 ≤ 13 * b ^ 2 := by
  have hb0 : 0 ≤ b := le_trans (norm_nonneg _) (hb (fun _ => 1) fun _ => Or.inl rfl)
  by_cases hz : ∃ k, x k = 0
  · -- degenerate case
    obtain ⟨k, hk⟩ := hz
    have hQ := sum_sq_le hb
    have hall : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
    have hd : ‖x 0‖ = 0 ∨ ‖x 1‖ = 0 ∨ ‖x 2‖ = 0 ∨ ‖x 3‖ = 0 := by
      rcases hall k with rfl | rfl | rfl | rfl
      · exact Or.inl (by rw [hk, norm_zero])
      · exact Or.inr (Or.inl (by rw [hk, norm_zero]))
      · exact Or.inr (Or.inr (Or.inl (by rw [hk, norm_zero])))
      · exact Or.inr (Or.inr (Or.inr (by rw [hk, norm_zero])))
    have h3 := degen hd
    simp only [Fin.sum_univ_four]
    nlinarith [hQ, h3, sq_nonneg b]
  · have hz' : ∀ k, x k ≠ 0 := fun k hk => hz ⟨k, hk⟩
    obtain ⟨lam, hlam, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
    -- the support of the dependence has at least two elements
    have hsingle : ∃ j, j ≠ i0 ∧ lam j ≠ 0 := by
      by_contra hcon
      have hcon' : ∀ j, j ≠ i0 → lam j = 0 := by
        intro j hj
        by_contra hj0
        exact hcon ⟨j, hj, hj0⟩
      have hsum : ∑ i, lam i • x i = lam i0 • x i0 :=
        Finset.sum_eq_single i0 (fun j _ hj => by rw [hcon' j hj, zero_smul])
          (fun h => absurd (Finset.mem_univ i0) h)
      rw [hsum] at hlam
      exact hz' i0 ((smul_eq_zero.1 hlam).resolve_left hi0)
    obtain ⟨j0, hj0ne, hj0⟩ := hsingle
    -- move an index of minimal `|lam|` to position 3
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4))
      (fun i => |lam i|) ⟨0, Finset.mem_univ 0⟩
    have hσ3 : (Equiv.swap k (3 : Fin 4)) 3 = k := Equiv.swap_apply_right k 3
    have hcnn : ∀ i, 0 ≤ |lam ((Equiv.swap k (3 : Fin 4)) i)| := fun i => abs_nonneg _
    have hmin : ∀ i, |lam ((Equiv.swap k (3 : Fin 4)) 3)|
        ≤ |lam ((Equiv.swap k (3 : Fin 4)) i)| := by
      intro i
      rw [hσ3]
      exact hk _ (Finset.mem_univ _)
    have hrel : ∑ i, |lam ((Equiv.swap k (3 : Fin 4)) i)|
        • (sgn' (lam ((Equiv.swap k (3 : Fin 4)) i)) • x ((Equiv.swap k (3 : Fin 4)) i)) = 0 := by
      have h : ∀ i : Fin 4, |lam ((Equiv.swap k (3 : Fin 4)) i)|
          • (sgn' (lam ((Equiv.swap k (3 : Fin 4)) i)) • x ((Equiv.swap k (3 : Fin 4)) i))
          = lam ((Equiv.swap k (3 : Fin 4)) i) • x ((Equiv.swap k (3 : Fin 4)) i) := by
        intro i
        rw [smul_smul, abs_mul_sgn']
      simp only [h]
      rw [Equiv.sum_comp (Equiv.swap k (3 : Fin 4)) fun j => lam j • x j]
      exact hlam
    have hPpos : 0 < |lam ((Equiv.swap k (3 : Fin 4)) 0)| * |lam ((Equiv.swap k (3 : Fin 4)) 1)|
        + |lam ((Equiv.swap k (3 : Fin 4)) 0)| * |lam ((Equiv.swap k (3 : Fin 4)) 2)|
        + |lam ((Equiv.swap k (3 : Fin 4)) 1)| * |lam ((Equiv.swap k (3 : Fin 4)) 2)| := by
      refine P_pos (c := fun i => |lam ((Equiv.swap k (3 : Fin 4)) i)|) hcnn hmin
        (i := (Equiv.swap k (3 : Fin 4)).symm i0) (j := (Equiv.swap k (3 : Fin 4)).symm j0)
        ?_ ?_ ?_
      · exact fun h => hj0ne (by
          have := congrArg (Equiv.swap k (3 : Fin 4)) h
          simpa using this.symm)
      · simpa [Equiv.apply_symm_apply] using abs_ne_zero.2 hi0
      · simpa [Equiv.apply_symm_apply] using abs_ne_zero.2 hj0
    have hmain := core_vec (x := fun i => sgn' (lam ((Equiv.swap k (3 : Fin 4)) i))
        • x ((Equiv.swap k (3 : Fin 4)) i))
      (c := fun i => |lam ((Equiv.swap k (3 : Fin 4)) i)|) (b := b)
      hcnn hmin hPpos hrel
      (flip_relabel_bound (Equiv.swap k (3 : Fin 4)) (isSign_sgn' _) hb)
    rw [flip_relabel_Lsum x (Equiv.swap k (3 : Fin 4)) (isSign_sgn' _)] at hmain
    exact hmain


/-- **Source Theorem 1.4.**  The sharp four-vector inequality in `ℝ³`. -/
theorem sharp (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    4 * Lsum x ^ 2 ≤ 13 * Mmax x ^ 2 := by
  have hdep : ¬ LinearIndependent ℝ x := by
    intro h
    have h2 := h.fintype_card_le_finrank
    simp at h2
  exact sharp_of_dep hdep fun e he => le_Mmax x he

/-! ### An optimizer, and the value of the optimization problem -/

private lemma norm_e3 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma inner_e3 (a b c a' b' c' : ℝ) :
    ⟪(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)), (!₂[a', b', c'] : EuclideanSpace ℝ (Fin 3))⟫
      = a * a' + b * b' + c * c' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

private noncomputable def pp : ℝ := Real.sqrt (9 / 104)
private noncomputable def qq : ℝ := Real.sqrt (4 / 39)

private lemma pp_sq : pp ^ 2 = 9 / 104 := Real.sq_sqrt (by norm_num)
private lemma qq_sq : qq ^ 2 = 4 / 39 := Real.sq_sqrt (by norm_num)

private lemma sqrt13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)

private lemma sqrt_9_52 : Real.sqrt (9 / 52) = 3 / 26 * Real.sqrt 13 := by
  rw [show (9 : ℝ) / 52 = (3 / 26) ^ 2 * 13 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_4_13 : Real.sqrt (4 / 13) = 2 / 13 * Real.sqrt 13 := by
  rw [show (4 : ℝ) / 13 = (2 / 13) ^ 2 * 13 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- An optimizer of the problem: three coplanar vectors of equal length `3ρ` summing to `0`
together with an orthogonal vector of length `4ρ`, `ρ = 1/√52`.  (An `O(3)`-image of the
tuple is chosen so that all Gram entries are rational.) -/
noncomputable def xstar : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[pp, -pp, 0], !₂[0, pp, -pp], !₂[-pp, 0, pp], !₂[qq, qq, qq]]

private lemma xstar0 : xstar 0 = !₂[pp, -pp, 0] := rfl
private lemma xstar1 : xstar 1 = !₂[0, pp, -pp] := rfl
private lemma xstar2 : xstar 2 = !₂[-pp, 0, pp] := rfl
private lemma xstar3 : xstar 3 = !₂[qq, qq, qq] := rfl

private lemma norm_xstar0 : ‖xstar 0‖ = 3 / 26 * Real.sqrt 13 := by
  rw [xstar0, norm_e3, show pp ^ 2 + (-pp) ^ 2 + (0 : ℝ) ^ 2 = 9 / 52 by
    linear_combination (2 : ℝ) * pp_sq, sqrt_9_52]

private lemma norm_xstar1 : ‖xstar 1‖ = 3 / 26 * Real.sqrt 13 := by
  rw [xstar1, norm_e3, show (0 : ℝ) ^ 2 + pp ^ 2 + (-pp) ^ 2 = 9 / 52 by
    linear_combination (2 : ℝ) * pp_sq, sqrt_9_52]

private lemma norm_xstar2 : ‖xstar 2‖ = 3 / 26 * Real.sqrt 13 := by
  rw [xstar2, norm_e3, show (-pp) ^ 2 + (0 : ℝ) ^ 2 + pp ^ 2 = 9 / 52 by
    linear_combination (2 : ℝ) * pp_sq, sqrt_9_52]

private lemma norm_xstar3 : ‖xstar 3‖ = 2 / 13 * Real.sqrt 13 := by
  rw [xstar3, norm_e3, show qq ^ 2 + qq ^ 2 + qq ^ 2 = 4 / 13 by
    linear_combination (3 : ℝ) * qq_sq, sqrt_4_13]

private lemma nsq0 : ‖xstar 0‖ ^ 2 = 9 / 52 := by
  rw [norm_xstar0]; linear_combination (9 / 676 : ℝ) * sqrt13_sq

private lemma nsq1 : ‖xstar 1‖ ^ 2 = 9 / 52 := by
  rw [norm_xstar1]; linear_combination (9 / 676 : ℝ) * sqrt13_sq

private lemma nsq2 : ‖xstar 2‖ ^ 2 = 9 / 52 := by
  rw [norm_xstar2]; linear_combination (9 / 676 : ℝ) * sqrt13_sq

private lemma nsq3 : ‖xstar 3‖ ^ 2 = 4 / 13 := by
  rw [norm_xstar3]; linear_combination (4 / 169 : ℝ) * sqrt13_sq

private lemma g01 : ⟪xstar 0, xstar 1⟫ = -(9 / 104) := by
  rw [xstar0, xstar1, inner_e3]; linear_combination -pp_sq

private lemma g02 : ⟪xstar 0, xstar 2⟫ = -(9 / 104) := by
  rw [xstar0, xstar2, inner_e3]; linear_combination -pp_sq

private lemma g12 : ⟪xstar 1, xstar 2⟫ = -(9 / 104) := by
  rw [xstar1, xstar2, inner_e3]; linear_combination -pp_sq

private lemma g03 : ⟪xstar 0, xstar 3⟫ = 0 := by
  rw [xstar0, xstar3, inner_e3]; ring

private lemma g13 : ⟪xstar 1, xstar 3⟫ = 0 := by
  rw [xstar1, xstar3, inner_e3]; ring

private lemma g23 : ⟪xstar 2, xstar 3⟫ = 0 := by
  rw [xstar2, xstar3, inner_e3]; ring

/-- For sign patterns, `e₀e₁ + e₀e₂ + e₁e₂ ≥ -1`. -/
private lemma three_signs {e0 e1 e2 : ℝ} (h0 : e0 = 1 ∨ e0 = -1) (h1 : e1 = 1 ∨ e1 = -1)
    (h2 : e2 = 1 ∨ e2 = -1) : -1 ≤ e0 * e1 + e0 * e2 + e1 * e2 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num

lemma Mmax_xstar : Mmax xstar ≤ 1 := by
  refine Mmax_le fun e he => ?_
  have hsq := norm_sum_sq_sign (x := xstar) he
  rw [nsq0, nsq1, nsq2, nsq3, g01, g02, g03, g12, g13, g23] at hsq
  have hs := three_signs (he 0) (he 1) (he 2)
  have hnn := norm_nonneg (∑ i, e i • xstar i)
  nlinarith [hsq, hs, hnn]

lemma Lsum_xstar : Lsum xstar = Real.sqrt 13 / 2 := by
  rw [Lsum, Fin.sum_univ_four, norm_xstar0, norm_xstar1, norm_xstar2, norm_xstar3]
  ring

lemma Lsum_xstar_sq : Lsum xstar ^ 2 = 13 / 4 := by
  rw [Lsum_xstar]
  linear_combination (1 / 4 : ℝ) * sqrt13_sq

/-! ### The value of the optimization problem -/

/-- **The value `13/4`.**  The optimization problem
`maximise (∑ᵢ ‖xᵢ‖)² subject to xᵢ ∈ ℝ³ and ‖∑ᵢ εᵢxᵢ‖ ≤ 1 for all sign patterns ε`
has maximum value `13/4`. -/
theorem isGreatest_sq :
    IsGreatest {v : ℝ | ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 3), Mmax x ≤ 1 ∧ v = Lsum x ^ 2}
      (13 / 4) := by
  constructor
  · exact ⟨xstar, Mmax_xstar, Lsum_xstar_sq.symm⟩
  · rintro v ⟨x, hx, rfl⟩
    have h := sharp x
    have h2 : Mmax x ^ 2 ≤ 1 := by nlinarith [Mmax_nonneg x]
    nlinarith [h, h2]

/-- **Source Corollary 1.6.**  Equivalently, the maximum of `∑ᵢ ‖xᵢ‖` under the same
constraint is `√13 / 2`. -/
theorem isGreatest_Lsum :
    IsGreatest {v : ℝ | ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 3), Mmax x ≤ 1 ∧ v = Lsum x}
      (Real.sqrt 13 / 2) := by
  constructor
  · exact ⟨xstar, Mmax_xstar, Lsum_xstar.symm⟩
  · rintro v ⟨x, hx, rfl⟩
    have h := isGreatest_sq.2 ⟨x, hx, rfl⟩
    have hL : 0 ≤ Lsum x := Finset.sum_nonneg fun i _ => norm_nonneg _
    nlinarith [h, hL, sqrt13_sq, Real.sqrt_nonneg 13]

end FourVec
