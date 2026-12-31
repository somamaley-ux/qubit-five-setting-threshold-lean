import QubitMeasurements.Five.Contacts

/-!
# Subtracting at most three facet slacks

A dimension argument for the decomposition (5.4) in §5.2 of Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates*.
The existence of a slack supported on the positive set is a separate input.
-/

namespace QubitSettings.Five.Cuts

local notation "Cube" => (Fin 5 → ℤˣ)

/-- Functions in `Q` that vanish wherever `f` vanishes. -/
def supportedFace (Q : Submodule ℝ (Cube → ℝ)) (f : Cube → ℝ) :
    Submodule ℝ (Cube → ℝ) where
  carrier := {g | g ∈ Q ∧ ∀ ε, f ε = 0 → g ε = 0}
  zero_mem' := ⟨Q.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro g h hg hh
    exact ⟨Q.add_mem hg.1 hh.1, fun ε he => by
      rw [Pi.add_apply, hg.2 ε he, hh.2 ε he, add_zero]⟩
  smul_mem' := by
    intro a g hg
    exact ⟨Q.smul_mem a hg.1, fun ε he => by rw [Pi.smul_apply, hg.2 ε he, smul_zero]⟩

lemma mem_supportedFace {Q : Submodule ℝ (Cube → ℝ)} {f g : Cube → ℝ} :
    g ∈ supportedFace Q f ↔ g ∈ Q ∧ ∀ ε, f ε = 0 → g ε = 0 := Iff.rfl

/-- Subtracting the minimum positive ratio preserves all zeros and adds a new one. -/
private lemma peel_one {Q : Submodule ℝ (Cube → ℝ)} {f : Cube → ℝ}
    (hq : f ∈ Q) (hn : ∀ ε, 0 ≤ f ε) {r : Row} (hs : slack r ∈ Q)
    (hr : ∀ ε, 0 ≤ slack r ε) (hp : ∃ ε, 0 < slack r ε)
    (hsupp : ∀ ε, 0 < slack r ε → 0 < f ε) :
    ∃ α : ℝ, 0 < α ∧ ∃ g ∈ Q, (∀ ε, 0 ≤ g ε) ∧
      Module.finrank ℝ (supportedFace Q g) < Module.finrank ℝ (supportedFace Q f) ∧
      ∀ ε, f ε = α * slack r ε + g ε := by
  let T := Finset.univ.filter (fun ε => 0 < slack r ε)
  have hT (ε : Cube) : ε ∈ T ↔ 0 < slack r ε := by simp [T]
  obtain ⟨δ, hδ⟩ := hp
  obtain ⟨η, hη, hmin⟩ := Finset.exists_min_image T (fun ε => f ε / slack r ε)
    ⟨δ, (hT δ).mpr hδ⟩
  have hpos := (hT η).mp hη
  let α := f η / slack r η
  let g := f - α • slack r
  have val (ε : Cube) : g ε = f ε - α * slack r ε := rfl
  have hzero (ε : Cube) (he : f ε = 0) : g ε = 0 := by
    have hz : slack r ε = 0 := by
      by_contra h
      exact (hsupp ε (lt_of_le_of_ne (hr ε) (Ne.symm h))).ne' he
    rw [val, he, hz, mul_zero, sub_zero]
  have hk : g η = 0 := by
    rw [val, show α * slack r η = f η from div_mul_cancel₀ _ hpos.ne', sub_self]
  refine ⟨α, div_pos (hsupp η hpos) hpos, g, Q.sub_mem hq (Q.smul_mem α hs), ?_, ?_, ?_⟩
  · intro ε
    rw [val, sub_nonneg]
    rcases (hr ε).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact hn ε
    · exact (le_div_iff₀ h).mp (hmin ε ((hT ε).mpr h))
  · apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge ?_ ?_
    · intro t ht
      exact ⟨ht.1, fun ε he => ht.2 ε (hzero ε he)⟩
    · intro hle
      have hm : f ∈ supportedFace Q f := ⟨hq, fun _ h => h⟩
      exact (hsupp η hpos).ne' ((hle hm).2 η hk)
  · intro ε
    rw [val]
    ring

/-- The supporting space has dimension at most three. Each nonzero remainder
allows one more subtraction. If the procedure stops early, split a coefficient
into positive parts so the statement always has three terms. -/
theorem peel_three (Q : Submodule ℝ (Cube → ℝ)) (hs : ∀ r : Row, slack r ∈ Q)
    (hex : ∀ f ∈ Q, (∀ ε, 0 ≤ f ε) → f ≠ 0 → ∃ r ∈ rows,
      (∀ ε, 0 ≤ slack r ε) ∧ (∃ ε, 0 < slack r ε) ∧ (∀ ε, 0 < slack r ε → 0 < f ε))
    {f : Cube → ℝ} (hq : f ∈ Q) (hn : ∀ ε, 0 ≤ f ε) (hf : f ≠ 0)
    (hd : Module.finrank ℝ (supportedFace Q f) ≤ 3) :
    ∃ a b c : Row, a ∈ rows ∧ b ∈ rows ∧ c ∈ rows ∧
      ∃ α β δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < δ ∧
        ∀ ε, f ε = α * slack a ε + β * slack b ε + δ * slack c ε := by
  obtain ⟨a, ha, ha₁, ha₂, ha₃⟩ := hex f hq hn hf
  obtain ⟨α, hα, g, hg, hgn, hgd, hfg⟩ := peel_one hq hn (hs a) ha₁ ha₂ ha₃
  by_cases hg₀ : g = 0
  · refine ⟨a, a, a, ha, ha, ha, α / 3, α / 3, α / 3, by positivity, by positivity,
      by positivity, fun ε => ?_⟩
    rw [hfg, hg₀, Pi.zero_apply]
    ring
  obtain ⟨b, hb, hb₁, hb₂, hb₃⟩ := hex g hg hgn hg₀
  obtain ⟨β, hβ, k, hk, hkn, hkd, hgk⟩ := peel_one hg hgn (hs b) hb₁ hb₂ hb₃
  by_cases hk₀ : k = 0
  · refine ⟨a, b, b, ha, hb, hb, α, β / 2, β / 2, hα, by positivity, by positivity,
      fun ε => ?_⟩
    rw [hfg, hgk, hk₀, Pi.zero_apply]
    ring
  obtain ⟨c, hc, hc₁, hc₂, hc₃⟩ := hex k hk hkn hk₀
  obtain ⟨δ, hδ, l, hl, _, hld, hkl⟩ := peel_one hk hkn (hs c) hc₁ hc₂ hc₃
  have hl₀ : l = 0 := by
    by_contra h
    have hpos : 0 < Module.finrank ℝ (supportedFace Q l) := by
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      exact ⟨⟨l, hl, fun _ he => he⟩, fun he => h (congrArg Subtype.val he)⟩
    omega
  refine ⟨a, b, c, ha, hb, hc, α, β, δ, hα, hβ, hδ, fun ε => ?_⟩
  rw [hfg, hgk, hkl, hl₀, Pi.zero_apply]
  ring

end QubitSettings.Five.Cuts
