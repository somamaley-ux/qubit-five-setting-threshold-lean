import QubitMeasurements.Five.Masks
import QubitMeasurements.Five.Quadratic
import QubitMeasurements.Five.Star

/-!
# Extracting a supported cut

A local proof of the cone step in Maley §5.2. At a maximum positive
vertex of a nonnegative quadratic, read the values at Hamming distances
one and two. Their degree identity forces a whole triangle or pentagon
inside the positive support. Only the five-bit support lookup is finite.
-/

namespace QubitSettings.Five.Cuts

local notation "S" => Fin 5 → ℤˣ

private def coeff (a b i : Fin 5) : ℤ :=
  (if a = i then -1 else 1) * (if b = i then -1 else 1)

private lemma pair_degree (a b i : Fin 5) (ε : S) :
    let f := fun η : S => ((η a : ℤ) : ℝ) * ((η b : ℤ) : ℝ)
    (∑ j, f (toggle i (toggle j ε))) =
      f (toggle i ε) + (∑ j, f (toggle j ε)) - f ε := by
  intro f
  have tab : ∀ a b i : Fin 5,
      ∑ j, coeff a b i * coeff a b j =
        coeff a b i + (∑ j, coeff a b j) - 1 := by decide +kernel
  have ht : ∑ j, (coeff a b i : ℝ) * coeff a b j =
      (coeff a b i : ℝ) + (∑ j, (coeff a b j : ℝ)) - 1 := by exact_mod_cast tab a b i
  have htog (i) (η : S) : f (toggle i η) = (coeff a b i : ℝ) * f η := by
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [f, toggle, coeff, ha, hb]
  simp only [htog, ← mul_assoc, ← Finset.sum_mul, ht]
  ring

private lemma degree {f : S → ℝ} (hf : f ∈ quadratics) (ε : S) (i : Fin 5) :
    (∑ j, if i = j then 0 else f (toggle i (toggle j ε))) =
      f (toggle i ε) + ((∑ j, f (toggle j ε)) - 2 * f ε) := by
  have deg : ∀ g ∈ quadratics, (∑ j, g (toggle i (toggle j ε))) =
      g (toggle i ε) + (∑ j, g (toggle j ε)) - g ε := by
    intro g hg
    refine quadratic_induction (P := fun q => (∑ j, q (toggle i (toggle j ε))) =
        q (toggle i ε) + (∑ j, q (toggle j ε)) - q ε)
      ?_ (fun a b => pair_degree a b i ε) ?_ ?_ hg
    · simp
    · intro f g hf hg
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      linarith only [hf, hg]
    · intro r f hf
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf]
      ring
  have hinv : toggle i (toggle i ε) = ε := by
    funext k
    by_cases h : k = i <;> simp [toggle, h]
  have he (j : Fin 5) : (if i = j then 0 else f (toggle i (toggle j ε))) =
      f (toggle i (toggle j ε)) - (if i = j then f ε else 0) := by
    by_cases h : i = j
    · subst j; simp [hinv]
    · simp [h]
  simp only [he, Finset.sum_sub_distrib, deg f hf, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  ring

private lemma even_quad {f : S → ℝ} (hf : f ∈ quadratics) (ε : S) :
    f (-ε) = f ε := by
  refine quadratic_induction (P := fun g => g (-ε) = g ε) rfl ?_ ?_ ?_ hf
  · intros; simp
  · intro f g hf hg
    simp only [Pi.add_apply, hf, hg]
  · intro r f hf
    simp only [Pi.smul_apply, hf]

private lemma local_support {f : S → ℝ} (hf : f ∈ quadratics) (hn : ∀ ε, 0 ≤ f ε)
    (ε : S) (hp : 0 < f ε) (hmax : ∀ η, f η ≤ f ε) :
    (∀ i, 0 < f (toggle i ε)) ∨ ∃ i j, i ≠ j ∧ 0 < f (toggle i ε) ∧
      0 < f (toggle j ε) ∧ 0 < f (toggle i (toggle j ε)) := by
  let m i := f (toggle i ε)
  let b (i j : Fin 5) := if i = j then 0 else f (toggle i (toggle j ε))
  have hb (i j) : 0 ≤ b i j := by
    unfold b
    split
    · exact le_rfl
    · exact hn _
  have hs (i j) : b i j = b j i := by
    have ht : toggle i (toggle j ε) = toggle j (toggle i ε) := by
      funext k
      unfold toggle
      split_ifs <;> rfl
    simp only [b, ht, eq_comm (a := i) (b := j)]
  rcases star (m := m) (c := (∑ j, m j) - 2 * f ε) hp (fun _ => hn _)
      (fun _ => hmax _) hb hs (by simp [b]) (degree hf ε) (by ring) with h | ⟨i,j,hi,hj,hb⟩
  · exact .inl h
  · by_cases he : i = j
    · simp [b, he] at hb
    · exact .inr ⟨i, j, he, hi, hj, by simpa [b, he] using hb⟩

/-- A nonzero nonnegative quadratic on the sign cube contains the
positive support of at least one of the 56 normalized facet slacks. -/
theorem supported_slack (f : S → ℝ) (hf : f ∈ quadratics) (hn : ∀ ε, 0 ≤ f ε)
    (h : f ≠ 0) :
    ∃ r ∈ rows, (∀ ε, 0 ≤ slack r ε) ∧ (∃ ε, 0 < slack r ε) ∧
      (∀ ε, 0 < slack r ε → 0 < f ε) := by
  obtain ⟨ε, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax (η : S) := hm η (Finset.mem_univ η)
  have hp : 0 < f ε := by
    by_contra! he
    exact h (funext fun η => le_antisymm ((hmax η).trans he) (hn η))
  exact supported_row (even_quad hf) ε hp (local_support hf hn ε hp hmax)

end QubitSettings.Five.Cuts
