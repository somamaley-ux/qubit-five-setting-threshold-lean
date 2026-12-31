import QubitMeasurements.Five.Root
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The stationary equations for five settings

Following Amos J. Maley, *Extremal Binary Qubit Measurements: Rigidity, Thresholds,
and Cut Certificates*, §5.4. The local variables `x` and `y` stand for `z` and `v`.
-/

namespace QubitSettings.Five

/-- Eliminate the fourth powers before clearing the remaining denominators.
The two equations imply the isolating interval as well as the polynomial. -/
lemma stationary_parameters {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hu₂ : u ^ 2 + x ^ 2 = 1) (he : 0 < 1 - 2 * x ^ 2)
    (h₁ : 2 * (1 + 2 * x ^ 2) * u - 4 * y ^ 3 = (1 - 4 * y ^ 4) / y)
    (h₂ : 4 * x * (1 - 2 * x ^ 3) * u / (1 - 2 * x ^ 2) = (1 - 4 * y ^ 4) / y) :
    x = z ∧ u = √(1 - z ^ 2) ∧ y = 1 / (2 * √(1 - z ^ 2) * (1 + 2 * z ^ 2)) := by
  have hv : 2 * u * (1 + 2 * x ^ 2) * y = 1 := by
    linarith only [(eq_div_iff hy.ne').mp h₁]
  have h₃ : u * (1 - 2 * x) = 2 * (1 - 2 * x ^ 2) * y ^ 3 := by
    apply mul_right_cancel₀ hy.ne'
    have hh := (div_eq_div_iff he.ne' hy.ne').mp h₂
    linear_combination ((1 - 2 * x ^ 2) / 2) * hv - hh / 2
  have hlt : x < 1 / 2 := by
    by_contra! hx'
    have hn := mul_nonpos_of_nonneg_of_nonpos hu.le (show 1 - 2 * x ≤ 0 by linarith)
    have hp : 0 < 2 * (1 - 2 * x ^ 2) * y ^ 3 := by positivity
    linarith
  have hsq : 1 - x ^ 2 = u ^ 2 := by linarith
  have hpoly : poly x = 0 := by
    unfold poly
    rw [hsq]
    apply sub_eq_zero.mpr
    calc
      _ = 4 * (1 + 2 * x ^ 2) ^ 3 * u ^ 3 * (u * (1 - 2 * x)) := by ring
      _ = (1 - 2 * x ^ 2) * (2 * u * (1 + 2 * x ^ 2) * y) ^ 3 := by rw [h₃]; ring
      _ = _ := by rw [hv]; ring
  have hxz := z_unique hx hlt hpoly
  rw [← hxz, hsq, Real.sqrt_sq hu.le]
  refine ⟨rfl, rfl, (eq_div_iff (by positivity)).2 ?_⟩
  linarith only [hv]

/-- The envelope of a symmetric pair, parametrized by squared lengths. -/
noncomputable def pairValue (p q : ℝ) : ℝ := √(2 * ((p + q) - √q * √(p + q)))

/-- The length sum of the symmetric realization. -/
noncomputable def objective (p q w : ℝ) : ℝ := √q + pairValue p q + pairValue w p

private lemma pair_sq {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : √q = √(p + q) * (1 - 2 * x ^ 2)) :
    2 * ((p + q) - √q * √(p + q)) = (2 * √(p + q) * x) ^ 2 := by
  rw [h]
  linear_combination -2 * Real.sq_sqrt (show 0 ≤ p + q by positivity)

lemma pairValue_eq {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x)
    (h : √q = √(p + q) * (1 - 2 * x ^ 2)) :
    pairValue p q = 2 * √(p + q) * x := by
  unfold pairValue
  rw [pair_sq hp hq h, Real.sqrt_sq (by positivity)]

private lemma pair_deriv {a b : ℝ → ℝ} {A B p q x : ℝ} (ha : HasDerivAt a A 0)
    (hb : HasDerivAt b B 0) (hap : a 0 = p) (hbq : b 0 = q)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (h : √q = √(p + q) * (1 - 2 * x ^ 2)) :
    HasDerivAt (fun t => pairValue (a t) (b t))
      (A * ((1 + 2 * x ^ 2) / (4 * √(p + q) * x)) - B * (x ^ 3 / √q)) 0 := by
  have d₁ := (ha.add hb).sqrt (show (a + b) 0 ≠ 0 by
    change a 0 + b 0 ≠ 0
    rw [hap, hbq]
    positivity)
  have d₂ := hb.sqrt (show b 0 ≠ 0 by rw [hbq]; positivity)
  have d₃ := ((ha.add hb).sub (d₂.mul d₁)).const_mul 2
  have dn : 2 * ((a 0 + b 0) - √(b 0) * √(a 0 + b 0)) ≠ 0 := by
    rw [hap, hbq, pair_sq hp hq h]
    positivity
  have d := d₃.sqrt dn
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hap, hbq,
    pair_sq hp hq h, Real.sqrt_sq (show 0 ≤ 2 * √(p + q) * x by positivity)] at d
  unfold pairValue
  convert d using 1
  field_simp
  rw [h]
  ring

private lemma pair_parameter {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ x : ℝ, 0 < x ∧ 0 < 1 - 2 * x ^ 2 ∧ √q = √(p + q) * (1 - 2 * x ^ 2) := by
  have h : 0 < √q / √(p + q) := by positivity
  have hlt : √q / √(p + q) < 1 := by
    rw [div_lt_one (by positivity)]
    exact Real.sqrt_lt_sqrt hq.le (by linarith)
  let x := √((1 - √q / √(p + q)) / 2)
  have hx : 0 < (1 - √q / √(p + q)) / 2 := by linarith
  have hx₂ : 1 - 2 * x ^ 2 = √q / √(p + q) := by
    dsimp [x]
    rw [Real.sq_sqrt hx.le]
    ring
  refine ⟨x, Real.sqrt_pos.2 hx, by rw [hx₂]; exact h, ?_⟩
  rw [hx₂]
  field_simp

private lemma gradients {p q w x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w)
    (hx : 0 < x) (hy : 0 < y)
    (hex : √q = √(p + q) * (1 - 2 * x ^ 2)) (hmy : √p = √(w + p) * (1 - 2 * y ^ 2))
    (hmax : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = p + q + w →
      objective a b c ≤ objective p q w) :
    (1 + 2 * x ^ 2) / (4 * √(p + q) * x) - y ^ 3 / √p =
      (1 + 2 * y ^ 2) / (4 * √(w + p) * y) ∧
    1 / (2 * √q) - x ^ 3 / √q = (1 + 2 * y ^ 2) / (4 * √(w + p) * y) := by
  have d₀ := hasDerivAt_id' (0 : ℝ)
  have d₁ := d₀.const_add p
  have d₂ := d₀.const_add q
  have d₃ := d₀.const_sub w
  have d₄ := hasDerivAt_const (0 : ℝ) p
  have d₅ := hasDerivAt_const (0 : ℝ) q
  constructor
  · have hm : IsLocalMax (fun t => objective (p + t) q (w - t)) 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hp) hw] with t ht
      simp only [add_zero, sub_zero]
      exact hmax _ _ _ (by linarith [ht.1]) hq (by linarith [ht.2]) (by ring)
    have da := pair_deriv d₁ d₅ (add_zero p) rfl hp hq hx hex
    have db := pair_deriv d₃ d₁ (sub_zero w) (add_zero p) hw hp hy hmy
    have hd := hm.hasDerivAt_eq_zero ((da.const_add (√q)).add db)
    linarith only [hd]
  · have hm : IsLocalMax (fun t => objective p (q + t) (w - t)) 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hq) hw] with t ht
      simp only [add_zero, sub_zero]
      exact hmax _ _ _ hp (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
    have da := pair_deriv d₄ d₂ rfl (add_zero q) hp hq hx hex
    have db := pair_deriv d₃ d₄ (sub_zero w) rfl hw hp hy hmy
    have dq := d₂.sqrt (show q + 0 ≠ 0 by simpa using hq.ne')
    have hd := hm.hasDerivAt_eq_zero ((dq.add da).add db)
    rw [add_zero] at hd
    linarith only [hd]

private lemma scaled_gradients {r K m e x y u : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hm : 0 < m) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hu₂ : u ^ 2 + x ^ 2 = 1) (hex : 0 < 1 - 2 * x ^ 2)
    (h₁ : e = r * (1 - 2 * x ^ 2)) (h₂ : m = K * (1 - 2 * y ^ 2))
    (h₃ : m = 2 * x * u * r)
    (h₄ : (1 + 2 * x ^ 2) / (4 * r * x) - y ^ 3 / m = (1 + 2 * y ^ 2) / (4 * K * y))
    (h₅ : 1 / (2 * e) - x ^ 3 / e = (1 + 2 * y ^ 2) / (4 * K * y)) :
    x = z ∧ u = √(1 - z ^ 2) ∧ y = 1 / (2 * √(1 - z ^ 2) * (1 + 2 * z ^ 2)) := by
  have h₆ : 4 * m * ((1 + 2 * y ^ 2) / (4 * K * y)) = (1 - 4 * y ^ 4) / y := by
    rw [h₂]
    field_simp
    ring
  apply stationary_parameters hx hy hu hu₂ hex
  · rw [← h₆, ← h₄]
    field_simp
    rw [h₃]
    ring
  · rw [← h₆, ← h₅, h₃]
    apply (div_eq_iff hex.ne').mpr
    field_simp
    rw [h₁]
    ring

private lemma recover_value {r K m e x y u : ℝ} (hr : 0 < r) (he : 0 < 1 - 2 * y ^ 2)
    (h₁ : e = r * (1 - 2 * x ^ 2)) (h₂ : m = K * (1 - 2 * y ^ 2))
    (h₃ : m = 2 * x * u * r) (hcap : K ^ 2 + e ^ 2 = 1) :
    let t := x * u / (1 - 2 * y ^ 2)
    e + 2 * r * x + 2 * K * y =
      (4 * y * t + 2 * x + (1 - 2 * x ^ 2)) / √(4 * t ^ 2 + (1 - 2 * x ^ 2) ^ 2) := by
  intro t
  have hKt : K = 2 * t * r := by
    dsimp [t]
    field_simp
    linarith only [h₂, h₃]
  have hD : √(4 * t ^ 2 + (1 - 2 * x ^ 2) ^ 2) = 1 / r := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), div_pow (1 : ℝ) r 2]
    apply (eq_div_iff (by positivity)).mpr
    rw [hKt, h₁] at hcap
    linarith only [hcap]
  rw [hD, hKt, h₁]
  field_simp
  ring

/-- The ratios in Maley §5.4 are forced at every interior maximizer.
These determine the optimizer's geometric parameters before evaluating its length. -/
theorem objective_parameters_of_max {p q w : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w)
    (hsum : p + q + w = 1)
    (hmax : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
      objective a b c ≤ objective p q w) :
    let v := 1 / (2 * √(1 - z ^ 2) * (1 + 2 * z ^ 2))
    √q = √(p + q) * (1 - 2 * z ^ 2) ∧
    √p = √(w + p) * (1 - 2 * v ^ 2) ∧
    √p = 2 * z * √(1 - z ^ 2) * √(p + q) ∧
    0 < z ∧ 0 < v ∧ 0 < 1 - 2 * v ^ 2 := by
  obtain ⟨x, hx, he, h₁⟩ := pair_parameter hp hq
  obtain ⟨y, hy, hv, h₂⟩ := pair_parameter hw hp
  have hpos : 0 < 1 - x ^ 2 := by linarith
  let u := √(1 - x ^ 2)
  have hu : 0 < u := Real.sqrt_pos.2 hpos
  have hu₂ : u ^ 2 + x ^ 2 = 1 := by
    dsimp [u]
    rw [Real.sq_sqrt hpos.le]
    ring
  have h₃ : √p = 2 * x * u * √(p + q) := by
    have hh := congrArg (fun l : ℝ => l ^ 2) h₁
    rw [Real.sq_sqrt hq.le, mul_pow, Real.sq_sqrt (by positivity)] at hh
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hp.le, mul_pow, mul_pow,
      show u ^ 2 = 1 - x ^ 2 by linarith, Real.sq_sqrt (by positivity)]
    linarith only [hh]
  obtain ⟨g₁, g₂⟩ := gradients hp hq hw hx hy h₁ h₂
    (fun a b c ha hb hc habc => hmax a b c ha hb hc (habc.trans hsum))
  obtain ⟨hxz, hu', hy'⟩ := scaled_gradients (by positivity) (by positivity)
    (by positivity) (by positivity) hx hy hu hu₂ he h₁ h₂ h₃ g₁ g₂
  rw [hxz] at h₁ hx
  rw [hy'] at h₂ hy hv
  rw [hu', hxz] at h₃
  exact ⟨h₁, h₂, h₃, hx, hy, hv⟩

/-- Any interior maximum on the unit simplex has Maley's exact ratio.
Only two feasible one-dimensional variations are needed. -/
theorem objective_eq_of_max {p q w : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w)
    (hsum : p + q + w = 1)
    (hmax : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
      objective a b c ≤ objective p q w) :
    let v := 1 / (2 * √(1 - z ^ 2) * (1 + 2 * z ^ 2))
    let t := z * √(1 - z ^ 2) / (1 - 2 * v ^ 2)
    objective p q w =
      (4 * v * t + 2 * z + (1 - 2 * z ^ 2)) / √(4 * t ^ 2 + (1 - 2 * z ^ 2) ^ 2) := by
  obtain ⟨h₁, h₂, h₃, hx, hy, hv⟩ := objective_parameters_of_max hp hq hw hsum hmax
  have hcap : √(w + p) ^ 2 + √q ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hq.le]
    linarith
  have h := recover_value (by positivity) hv h₁ h₂ h₃ hcap
  unfold objective
  rw [pairValue_eq hp hq hx h₁, pairValue_eq hw hp hy h₂]
  exact h

end QubitSettings.Five
