import QubitMeasurements.Five.Coefficients
import QubitMeasurements.Five.Connectivity
import QubitMeasurements.Five.Contacts

/-!
# Five-setting reduction using the cap deficits

This is the part of Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*, §5, starting with eight contacts
and the existence of (5.4). No particular supports or signs are prescribed.
-/

namespace QubitSettings.Five.Cuts

variable {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}

/-- A positive combination of at most three facet slacks, as in (5.4).
Repeating a row and splitting its weight accommodates one or two terms. -/
def ThreeSlacks (x : Fin 5 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ a b c : Row, a ∈ rows ∧ b ∈ rows ∧ c ∈ rows ∧
    ∃ α β δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < δ ∧
      ∀ ε : Fin 5 → ℤˣ, 1 - ‖∑ i, ε i • x i‖ ^ 2 =
        α * slack a ε + β * slack b ε + δ * slack c ε

private lemma align {a b c : Row}
    (hg : GramRows x (entrySign a) (entrySign b) (entrySign c))
    (hs : standard a b c) :
    ∃ (σ : Equiv.Perm (Fin 5)) (s : Fin 5 → ℤˣ), ThreeNormals (fun i => s i • x (σ i)) := by
  obtain ⟨σ, s, u, v, w, hσ, h₁, h₂, h₃⟩ := standard_labels hs
  exact ⟨Equiv.ofBijective σ hσ, s, threeNormals_of_aligned (hg.transport hσ h₁ h₂ h₃)⟩

/-- A nonisolated tuple with eight or more contacts and a three-slack
representation can be put in the canonical Gram form by signed permutations. -/
lemma permutation_of_contacts
    (hn : ∀ i, ∃ j, i ≠ j ∧ inner ℝ (x i) (x j) ≠ 0)
    (h8 : EightContacts x) (hd : ThreeSlacks x) :
    ∃ (σ : Equiv.Perm (Fin 5)) (s : Fin 5 → ℤˣ), ThreeNormals (fun i => s i • x (σ i)) := by
  obtain ⟨a, b, c, ha, hb, hc, α, β, δ, hα, hβ, hδ, he⟩ := hd
  have hg : GramRows x (entrySign a) (entrySign b) (entrySign c) :=
    gram_of_slacks hα hβ hδ he
  obtain ⟨hcover, hinc⟩ := cover_incoherent ha hb hc hg hn
  have hsmall := few_excluded ha hb hc hα hβ hδ he h8
  rcases classification ha hb hc hcover hsmall hinc with h | h | h | h | h | h
  · exact align hg h
  · exact align hg.rotate h
  · exact align hg.rotate.rotate h
  · exact align hg.swap h
  · exact align hg.swap.rotate h
  · exact align hg.swap.rotate.rotate h

/-- The value reduction needs only the existence of an aligned tuple. -/
lemma align_of_contacts (hf : maxSignedSum x ≤ 1)
    (hn : ∀ i, ∃ j, i ≠ j ∧ inner ℝ (x i) (x j) ≠ 0)
    (h8 : EightContacts x) (hd : ThreeSlacks x) :
    ∃ y : Fin 5 → EuclideanSpace ℝ (Fin 3),
      maxSignedSum y ≤ 1 ∧ normSum y = normSum x ∧ ThreeNormals y := by
  obtain ⟨σ, s, hg⟩ := permutation_of_contacts hn h8 hd
  obtain ⟨hy, hl⟩ := switch_feasible hf σ.bijective s
  exact ⟨_, hy, hl, hg⟩

end QubitSettings.Five.Cuts
