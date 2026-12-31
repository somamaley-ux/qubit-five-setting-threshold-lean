import QubitMeasurements.Five.Coherent
import QubitMeasurements.Five.Transport
import QubitMeasurements.Five.Label

/-!
# Coverage and incoherence of the facet rows

Two of the finite tests in §5.2 of Amos J. Maley, *Extremal Binary Qubit Measurements:
Rigidity, Thresholds, and Cut Certificates*. After a coherent switch, each support
would be a clique of negative inner products. Any two of these cliques intersect.
-/

namespace QubitSettings.Five.Cuts

variable {x : Fin 5 → EuclideanSpace ℝ (Fin 3)}

private lemma row_bounds {r : Row} (h : r ∈ rows) :
    r.support < 32 ∧ 3 ≤ (block r.support).card := by
  rw [block_card]
  exact (show ∀ d ∈ rows, d.support < 32 ∧ 3 ≤ bits 5 d.support by decide +kernel) r h

private lemma cover_bits {u v w : ℕ} (hu : u < 32) (hv : v < 32) (hw : w < 32)
    (h : ∀ i : Fin 5, i ∈ block u ∨ i ∈ block v ∨ i ∈ block w) : u ||| v ||| w = 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · have h31 : (31 : ℕ).testBit i = true := by interval_cases i <;> decide
    rw [h31, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, or_assoc]
    simpa only [mem_block] using h ⟨i, hi⟩
  · have he : 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
    have off {n : ℕ} (hn : n < 2 ^ i) : n.testBit i = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]
    rw [Nat.testBit_or, Nat.testBit_or, off (hu.trans_le he),
      off (hv.trans_le he), off (hw.trans_le he),
      off (show 31 < 2 ^ i by omega)]
    rfl

private def unsigned (u : ℕ) : Fin 5 → ℤ := entrySign ⟨u, 0⟩

private lemma unsigned_nonneg (u : ℕ) (i : Fin 5) : 0 ≤ (unsigned u i : ℝ) := by
  cases hi : u.testBit i.val <;> simp [unsigned, entrySign, hi]

private lemma switched_unsigned {a : Row} {s : ℕ} (h : agrees a s) :
    ∃ d : ℤˣ, ∀ i : Fin 5, (switchAt s i : ℤ) * entrySign a i =
      (d : ℤ) * unsigned a.support i :=
  switched (a := a) (u := a.support) (n := 0) (s := s) (by
    simpa [agrees, changesTo] using h)

private lemma unsigned_negative {u v w : ℕ}
    (hg : GramRows x (unsigned u) (unsigned v) (unsigned w))
    {i j : Fin 5} (hi : i ∈ block u) (hj : j ∈ block u) (hij : i ≠ j) :
    inner ℝ (x i) (x j) < 0 := by
  obtain ⟨α, β, δ, ha, hb, hd, hg⟩ := hg
  have h₁ : unsigned u i = 1 := by simp [unsigned, entrySign, (mem_block u i).mp hi]
  have h₂ : unsigned u j = 1 := by simp [unsigned, entrySign, (mem_block u j).mp hj]
  rw [hg i j hij, neg_lt_zero, h₁, h₂, Int.cast_one, mul_one, mul_one]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha
    (mul_nonneg (mul_nonneg hb.le (unsigned_nonneg v i)) (unsigned_nonneg v j)))
    (mul_nonneg (mul_nonneg hd.le (unsigned_nonneg w i)) (unsigned_nonneg w j))

private lemma unsigned_impossible {u v w : ℕ}
    (hu : 3 ≤ (block u).card) (hv : 3 ≤ (block v).card) (hw : 3 ≤ (block w).card)
    (h : ∀ i : Fin 5, i ∈ block u ∨ i ∈ block v ∨ i ∈ block w)
    (hg : GramRows x (unsigned u) (unsigned v) (unsigned w)) : False := by
  apply no_coherent_frame x
  · obtain ⟨α, β, δ, ha, hb, hd, hg⟩ := hg
    intro i j hij
    rw [hg i j hij, neg_nonpos]
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg ha.le (unsigned_nonneg u i)) (unsigned_nonneg u j))
      (mul_nonneg (mul_nonneg hb.le (unsigned_nonneg v i)) (unsigned_nonneg v j)))
      (mul_nonneg (mul_nonneg hd.le (unsigned_nonneg w i)) (unsigned_nonneg w j))
  · have neighbors (i : Fin 5) : ∃ S : Finset (Fin 5), 3 ≤ S.card ∧
        ∀ j ∈ S, i ≠ j → inner ℝ (x i) (x j) < 0 := by
      rcases h i with hi | hi | hi
      · exact ⟨block u, hu, fun j hj => unsigned_negative hg hi hj⟩
      · exact ⟨block v, hv, fun j hj => unsigned_negative hg.rotate hi hj⟩
      · exact ⟨block w, hw, fun j hj => unsigned_negative hg.rotate.rotate hi hj⟩
    intro i j hij
    obtain ⟨S, hs, hi⟩ := neighbors i
    obtain ⟨T, ht, hj⟩ := neighbors j
    obtain ⟨k, hk⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ S) (Finset.subset_univ T) (by simp; omega)
    obtain ⟨hki, hkj⟩ := Finset.mem_inter.mp hk
    by_cases hik : i = k
    · subst k
      left
      rw [real_inner_comm]
      exact hj _ hkj hij.symm
    by_cases hjk : j = k
    · subst k
      exact Or.inl (hi _ hki hij)
    refine Or.inr ⟨k, hi _ hki hik, ?_⟩
    rw [real_inner_comm]
    exact hj _ hkj hjk

/-- An off-diagonal expansion with no isolated column passes the support
and common-switch tests. -/
theorem cover_incoherent {a b c : Row} (ha : a ∈ rows) (hb : b ∈ rows) (hc : c ∈ rows)
    (hg : GramRows x (entrySign a) (entrySign b) (entrySign c))
    (hn : ∀ i, ∃ j, i ≠ j ∧ inner ℝ (x i) (x j) ≠ 0) :
    a.support ||| b.support ||| c.support = 31 ∧
      ∀ s : ℕ, s < 16 → ¬ (agrees a s && agrees b s && agrees c s) = true := by
  have h (i : Fin 5) : i ∈ block a.support ∨ i ∈ block b.support ∨ i ∈ block c.support := by
    obtain ⟨j, hij, hne⟩ := hn i
    obtain ⟨α, β, δ, _, _, _, hh⟩ := hg
    rw [hh i j hij] at hne
    simp only [mem_block]
    by_contra! hz
    simp [entrySign, hz.1, hz.2.1, hz.2.2] at hne
  obtain ⟨ha₁, ha₂⟩ := row_bounds ha
  obtain ⟨hb₁, hb₂⟩ := row_bounds hb
  obtain ⟨hc₁, hc₂⟩ := row_bounds hc
  refine ⟨cover_bits ha₁ hb₁ hc₁ h, ?_⟩
  intro s _ hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨_, h₁⟩ := switched_unsigned hs.1.1
  obtain ⟨_, h₂⟩ := switched_unsigned hs.1.2
  obtain ⟨_, h₃⟩ := switched_unsigned hs.2
  exact unsigned_impossible ha₂ hb₂ hc₂ h (hg.transport Function.bijective_id h₁ h₂ h₃)

end QubitSettings.Five.Cuts
