import QubitMeasurements.Five.Contacts

/-!
# Infinitesimal rigidity forces eight contact pairs

Following the dimension count in Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates*,
Section 3, we impose three extra linear equations to remove infinitesimal
rotations. A further scalar records a common change in the contact derivatives.
Injectivity of this augmented map gives the lower bound of eight.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Five

private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Every sign pattern is one of the sixteen representatives or its negative. -/
private lemma representative (ε : Fin 5 → ℤˣ) :
    ∃ s ∈ List.range 16, ε = Cuts.switchAt s ∨ ε = -Cuts.switchAt s := by
  have table : ∀ a b c d : ℤˣ, ∃ s : Fin 16, ∀ i : Fin 5,
      ![a, b, c, d, (1 : ℤˣ)] i = Cuts.switchAt s.val i := by decide +kernel
  have fixed (η : Fin 5 → ℤˣ) (hη : η 4 = 1) :
      ∃ s ∈ List.range 16, η = Cuts.switchAt s := by
    obtain ⟨s, hs⟩ := table (η 0) (η 1) (η 2) (η 3)
    refine ⟨s.val, List.mem_range.mpr s.isLt, funext fun i => ?_⟩
    rw [← hs i]
    fin_cases i <;> simp [hη]
  rcases Int.units_eq_one_or (ε 4) with hp | hn
  · obtain ⟨s, hs, h⟩ := fixed ε hp
    exact ⟨s, hs, .inl h⟩
  · obtain ⟨s, hs, h⟩ := fixed (-ε) (by simp [hn])
    exact ⟨s, hs, .inr (neg_eq_iff_eq_neg.mp h)⟩

/-- Contact representatives among signs whose last coordinate is positive. -/
noncomputable def contactSet (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) : Finset ℕ :=
  (List.range 16).toFinset.filter fun s => ‖∑ i, Cuts.switchAt s i • x i‖ = 1

lemma contactSet_card (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) :
    (contactSet x).card = (List.range 16).countP
      (fun s => decide (‖∑ i, Cuts.switchAt s i • x i‖ = 1)) := by
  unfold contactSet
  exact List.Nodup.card_eq_countP List.nodup_range

private lemma test_all_signs {x y : Fin 5 → V} {t : ℝ}
    (h : ∀ s : ↥(contactSet x), ⟪∑ i, Cuts.switchAt s.val i • x i,
      ∑ i, Cuts.switchAt s.val i • y i⟫ = t)
    (ε : Fin 5 → ℤˣ) (hε : ‖∑ i, ε i • x i‖ = 1) :
    ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ = t := by
  obtain ⟨s, hs, rfl | rfl⟩ := representative ε
  · exact h ⟨s, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs, hε⟩⟩
  · have neg (z : Fin 5 → V) :
        (∑ i, (-Cuts.switchAt s) i • z i) = -(∑ i, Cuts.switchAt s i • z i) := by
      simp [Units.smul_def, Finset.sum_neg_distrib]
    rw [neg, norm_neg] at hε
    rw [neg, neg, inner_neg_left, inner_neg_right, neg_neg]
    exact h ⟨s, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs, hε⟩⟩

private lemma zero_of_span {b : Fin 3 → V} (hs : Submodule.span ℝ (Set.range b) = ⊤)
    {z : V} (hz : ∀ i, ⟪b i, z⟫ = 0) : z = 0 := by
  have h (v : V) (hv : v ∈ Submodule.span ℝ (Set.range b)) : ⟪v, z⟫ = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨i, rfl⟩ := hv; exact hz i
    | zero => simp
    | add _ _ _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul _ _ _ hu => rw [real_inner_smul_left, hu, mul_zero]
  exact inner_self_eq_zero.mp (h z (by rw [hs]; trivial))

/-- For a motion with zero symmetric Gram derivative, three upper-triangular
entries on a spanning triple determine the motion. -/
private lemma zero_of_three {x y : Fin 5 → V} {p : Fin 3 → Fin 5}
    (hs : Submodule.span ℝ (Set.range (x ∘ p)) = ⊤)
    (h : ∀ i j, ⟪x i, y j⟫ + ⟪x j, y i⟫ = 0)
    (h01 : ⟪x (p 0), y (p 1)⟫ = 0) (h02 : ⟪x (p 0), y (p 2)⟫ = 0)
    (h12 : ⟪x (p 1), y (p 2)⟫ = 0) : y = 0 := by
  have hp (j : Fin 3) : y (p j) = 0 := by
    apply zero_of_span hs
    intro i
    change ⟪x (p i), y (p j)⟫ = 0
    have hij := h (p i) (p j)
    have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;> linarith
  funext j
  apply zero_of_span hs
  intro i
  simpa [hp i] using h (p i) j

/-- The five length derivatives, contact derivatives plus a constant, and
three entries tested on a spanning triple. -/
noncomputable def contactTests (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) (p : Fin 3 → Fin 5) :
    ((Fin 5 → EuclideanSpace ℝ (Fin 3)) × ℝ) →ₗ[ℝ]
      ((Fin 5 → ℝ) × (↥(contactSet x) → ℝ) × ℝ × ℝ × ℝ) where
  toFun z := (fun i => ⟪x i, z.1 i⟫, fun s =>
    ⟪∑ i, Cuts.switchAt s.val i • x i, ∑ i, Cuts.switchAt s.val i • z.1 i⟫ + z.2,
    ⟪x (p 0), z.1 (p 1)⟫, ⟪x (p 0), z.1 (p 2)⟫, ⟪x (p 1), z.1 (p 2)⟫)
  map_add' y z := by
    ext <;> simp [smul_add, Finset.sum_add_distrib, inner_add_right]
    ring
  map_smul' r y := by
    have hs (s : ℕ) : (∑ i, Cuts.switchAt s i • r • y.1 i) =
        r • ∑ i, Cuts.switchAt s i • y.1 i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    ext <;> simp [hs, real_inner_smul_right, mul_add]

/-- Formula for the contact component of the augmented map. -/
lemma contactTests_apply (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) (p : Fin 3 → Fin 5)
    (z : (Fin 5 → EuclideanSpace ℝ (Fin 3)) × ℝ) (s : ↥(contactSet x)) :
    (contactTests x p z).2.1 s =
      ⟪∑ i, Cuts.switchAt s.val i • x i, ∑ i, Cuts.switchAt s.val i • z.1 i⟫ + z.2 :=
  rfl

/-- The common scalar is zero by the absence of a uniform contact decrease.
Rigidity and the three extra equations then force the motion to vanish. -/
theorem contactTests_injective {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hr : ∀ y : Fin 5 → EuclideanSpace ℝ (Fin 3), (∀ i, ⟪x i, y i⟫ = 0) →
      (∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
        ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ = 0) →
      ∀ i j, ⟪x i, y j⟫ + ⟪x j, y i⟫ = 0)
    (hs : ∀ y : Fin 5 → EuclideanSpace ℝ (Fin 3), (∀ i, ⟪x i, y i⟫ = 0) →
      (∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
        ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ = -1) → False) :
    ∃ p : Fin 3 → Fin 5, Function.Injective (contactTests x p) := by
  have hb := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range x)
  rw [hspan, finrank_top, finrank_euclideanSpace_fin] at hb
  obtain ⟨b, hb, htop, _⟩ := hb
  choose p hp using hb
  have hsp : Submodule.span ℝ (Set.range (x ∘ p)) = ⊤ := by
    rw [show x ∘ p = b from funext hp, htop]
  refine ⟨p, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨y, t⟩ hy
  have hd : ∀ i, ⟪x i, y i⟫ = 0 := fun i => congrFun (congrArg Prod.fst hy) i
  have hc := test_all_signs (x := x) (y := y) (t := -t) (fun s =>
    eq_neg_of_add_eq_zero_left (congrFun (congrArg (fun z => z.2.1) hy) s))
  have ht : t = 0 := by
    by_contra ht
    apply hs (t⁻¹ • y)
    · intro i
      simp [real_inner_smul_right, hd]
    · intro ε hε
      have he : (∑ i, ε i • (t⁻¹ • y) i) = t⁻¹ • ∑ i, ε i • y i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm (ε i) t⁻¹ (y i)
      rw [he, real_inner_smul_right, hc ε hε, mul_neg, inv_mul_cancel₀ ht]
  rw [ht, neg_zero] at hc
  exact Prod.ext (zero_of_three hsp (hr y hd hc) (congrArg (fun z => z.2.2.1) hy)
    (congrArg (fun z => z.2.2.2.1) hy) (congrArg (fun z => z.2.2.2.2) hy)) ht

/-- The augmented contact tests require at least eight antipodal contact pairs. -/
theorem eight_of_tests {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} {p : Fin 3 → Fin 5}
    (hinj : Function.Injective (contactTests x p)) : Cuts.EightContacts x := by
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_prod, Module.finrank_pi_fintype] at hd
  unfold Cuts.EightContacts
  rw [← contactSet_card]
  omega

/-- Contact-vanishing quadratic sign functions have dimension at most three.
Pair a motion and a constant with such a function. Their summed quadratic
form determines the contact tests when restricted to contacts. Keeping the
other eight test outputs therefore gives an injection into dimension ≤ 19. -/
theorem face_bound {x : Fin 5 → EuclideanSpace ℝ (Fin 3)} {p : Fin 3 → Fin 5}
    (hinj : Function.Injective (contactTests x p)) (Q F : Submodule ℝ ((Fin 5 → ℤˣ) → ℝ))
    (hd : Module.finrank ℝ Q ≤ 11)
    (he : ∀ (y : Fin 5 → EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      (fun ε : Fin 5 → ℤˣ => ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ + t) ∈ Q)
    (hF : F ≤ Q) (hz : ∀ f ∈ F, ∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 → f ε = 0) :
    Module.finrank ℝ F ≤ 3 := by
  let G : (((Fin 5 → V) × ℝ) × F) →ₗ[ℝ] ((Fin 5 → ℝ) × Q × ℝ × ℝ × ℝ) :=
    { toFun := fun z =>
        ((contactTests x p z.1).1,
        ⟨(fun ε : Fin 5 → ℤˣ =>
            ⟪∑ i, ε i • x i, ∑ i, ε i • z.1.1 i⟫ + z.1.2) + z.2.val,
          Q.add_mem (he _ _) (hF z.2.property)⟩,
        (contactTests x p z.1).2.2)
      map_add' := by
        intro a b
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · apply Subtype.ext
          funext ε
          simp [smul_add, Finset.sum_add_distrib, inner_add_right]
          ring
        · simp
      map_smul' := by
        intro r a
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · apply Subtype.ext
          funext ε
          have hsum : (∑ i, ε i • r • a.1.1 i) = r • ∑ i, ε i • a.1.1 i := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
          simp [hsum, real_inner_smul_right, mul_add]
        · simp }
  have hi : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, f⟩ hg
    have hzero (ε : Fin 5 → ℤˣ) :
        ⟪∑ i, ε i • x i, ∑ i, ε i • z.1 i⟫ + z.2 + f.val ε = 0 :=
      congrArg (fun w => w.2.1.val ε) hg
    have ht : contactTests x p z = 0 := by
      have h₁ := congrArg Prod.fst hg
      have h₂ := congrArg (fun w => w.2.2) hg
      refine Prod.ext h₁ (Prod.ext ?_ h₂)
      funext s
      have hh := hzero (Cuts.switchAt s.val)
      have hcontact : ‖∑ i, Cuts.switchAt s.val i • x i‖ = 1 :=
        (Finset.mem_filter.mp s.property).2
      rw [hz f.val f.property _ hcontact, add_zero] at hh
      exact hh
    have hzz : z = 0 := hinj (ht.trans (map_zero _).symm)
    subst z
    refine Prod.ext rfl ?_
    apply Subtype.ext
    funext ε
    simpa using hzero ε
  have bound := LinearMap.finrank_le_finrank_of_injective hi
  simp [Module.finrank_prod, Module.finrank_pi_fintype, V] at bound
  omega

end QubitSettings.Five
