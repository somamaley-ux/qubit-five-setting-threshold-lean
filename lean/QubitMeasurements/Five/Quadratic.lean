import QubitMeasurements.Five.Contacts

/-!
# Quadratic functions on the five-dimensional sign cube

The constant and ten distinct pair products span the functions needed to
evaluate Gram perturbations and facet slacks.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five.Cuts

private abbrev PairIndex := {p : Fin 5 × Fin 5 // p.1 < p.2}

private noncomputable def pairTerm (i j : Fin 5) (ε : Fin 5 → ℤˣ) : ℝ :=
  ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)

private noncomputable def generator : Option PairIndex → (Fin 5 → ℤˣ) → ℝ
  | none => fun _ => 1
  | some p => pairTerm p.val.1 p.val.2

/-- Constants and homogeneous quadratic functions restricted to sign vectors. -/
noncomputable def quadratics : Submodule ℝ ((Fin 5 → ℤˣ) → ℝ) :=
  Submodule.span ℝ (Set.range generator)

lemma quadratics_dim : Module.finrank ℝ quadratics ≤ 11 :=
  (finrank_range_le_card (R := ℝ) generator).trans (by decide)

lemma quadratic_induction {P : ((Fin 5 → ℤˣ) → ℝ) → Prop}
    (one : P (fun _ => 1))
    (pair : ∀ i j : Fin 5, P (fun ε => ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)))
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (r : ℝ) f, P f → P (r • f))
    {f : (Fin 5 → ℤˣ) → ℝ} (hf : f ∈ quadratics) : P f := by
  unfold quadratics at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    cases p with
    | none => exact one
    | some p => exact pair p.val.1 p.val.2
  | zero => simpa using smul 0 _ one
  | add f g _ _ hf hg => exact add f g hf hg
  | smul r f _ hf => exact smul r f hf

private lemma constant_mem : (fun _ => (1 : ℝ)) ∈ quadratics :=
  Submodule.subset_span ⟨none, rfl⟩

private lemma pair_mem (i j : Fin 5) : pairTerm i j ∈ quadratics := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Submodule.subset_span ⟨some ⟨(i, j), hij⟩, rfl⟩
  · have h : pairTerm i i = fun _ => 1 := by
      funext ε
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [pairTerm, h]
    rw [h]
    exact constant_mem
  · have h : pairTerm i j = pairTerm j i := by funext ε; exact mul_comm _ _
    rw [h]
    exact Submodule.subset_span ⟨some ⟨(j, i), hji⟩, rfl⟩

/-- Bilinear evaluations of the two signed sums lie in the same space. -/
lemma eval_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Fin 5 → E) (t : ℝ) :
    (fun ε : Fin 5 → ℤˣ => ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ + t) ∈ quadratics := by
  have h : (fun ε : Fin 5 → ℤˣ => ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ + t) =
      (∑ i, ∑ j, ⟪x i, y j⟫ • pairTerm i j) + t • (fun _ => (1 : ℝ)) := by
    funext ε
    rw [sum_inner]
    simp only [inner_sum, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_left, real_inner_smul_right, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_one, pairTerm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  refine quadratics.add_mem ?_ (quadratics.smul_mem t constant_mem)
  exact quadratics.sum_mem fun i _ => quadratics.sum_mem fun j _ =>
    quadratics.smul_mem _ (pair_mem i j)

lemma slack_mem (r : Row) : slack r ∈ quadratics := by
  let v := fun i => (entrySign r i : ℝ)
  have h : slack r = fun ε => ⟪∑ i, ε i • v i, ∑ i, ε i • v i⟫ + (-1 : ℝ) := by
    funext ε
    rw [real_inner_self_eq_norm_sq]
    rfl
  rw [h]
  exact eval_mem v v (-1)

end QubitSettings.Five.Cuts
