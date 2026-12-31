import QubitMeasurements.Five.Normals
import QubitMeasurements.Basic

/-!
# Signed coordinate labels for the three normals

Decode the finite test in Section 5.2 of Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates*,
as the three integer rows in (5.1).
-/

namespace QubitSettings.Five.Cuts

/-- Signed entry of a facet row, with zero outside its support. -/
def entrySign (r : Row) (i : Fin 5) : ℤ :=
  if r.support.testBit i.val then (if r.neg.testBit i.val then -1 else 1) else 0

/-- A coordinate sign encoded by a bit of the switch mask. -/
def switchAt (s : ℕ) (i : Fin 5) : ℤˣ :=
  if s.testBit i.val then -1 else 1

/-- A common coordinate switch reaches the target row up to an overall sign. -/
lemma switched {a : Row} {s u n : ℕ} (h : changesTo a s u n) :
    ∃ d : ℤˣ, ∀ i : Fin 5, (switchAt s i : ℤ) * entrySign a i =
      (d : ℤ) * entrySign ⟨u, n⟩ i := by
  simp only [changesTo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h | h⟩ := h
  · refine ⟨1, ?_⟩
    intro i
    rw [← h]
    simp only [switchAt, entrySign, mismatch, Nat.testBit_and, Nat.testBit_xor]
    cases a.support.testBit i.val <;> cases a.neg.testBit i.val <;>
      cases s.testBit i.val <;> decide
  · refine ⟨-1, ?_⟩
    intro i
    have hn : n = a.support ^^^ mismatch a s := by
      rw [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hn]
    simp only [switchAt, entrySign, mismatch, Nat.testBit_and, Nat.testBit_xor]
    cases a.support.testBit i.val <;> cases a.neg.testBit i.val <;>
      cases s.testBit i.val <;> decide

/-- The subset of the five coordinates selected by a mask. -/
def block (u : ℕ) : Finset (Fin 5) := Finset.univ.filter fun i => u.testBit i.val

lemma mem_block (u : ℕ) (i : Fin 5) : i ∈ block u ↔ u.testBit i.val := by
  simp [block]

lemma block_card (u : ℕ) : (block u).card = bits 5 u := by
  have aux (k : ℕ) : (∑ i : Fin k, if u.testBit i.val then 1 else 0) = bits k u := by
    induction k with
    | zero => simp [bits]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin k, if u.testBit i.val then 1 else 0) +
        (if u.testBit k then 1 else 0) = bits k u + ((u >>> k) &&& 1)
      rw [ih, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
      cases u.testBit k <;> rfl
  rw [block, Finset.card_filter]
  exact aux 5

/-- Decode the coordinate permutation, one switch per coordinate, and independent
signs for the whole rows, in precisely the order of (5.1). -/
theorem standard_labels {a b c : Row} (h : standard a b c) :
    ∃ (σ : Fin 5 → Fin 5) (s : Fin 5 → ℤˣ) (d e f : ℤˣ), Function.Bijective σ ∧
      (∀ i, (s i : ℤ) * entrySign a (σ i) = (d : ℤ) * ![-1,-1,0,1,0] i) ∧
      (∀ i, (s i : ℤ) * entrySign b (σ i) = (e : ℤ) * ![-1,-1,1,0,0] i) ∧
      (∀ i, (s i : ℤ) * entrySign c (σ i) = (f : ℤ) * ![0,0,1,-1,-1] i) := by
  obtain ⟨u,v,w,t,s,hu,hv,hw,ht,hall,_,ha,hb,hc⟩ := standard_spec h
  obtain ⟨i,j,_,hij⟩ := Finset.card_eq_two.mp ((block_card u).trans hu)
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp ((block_card v).trans hv)
  obtain ⟨l,hl⟩ := Finset.card_eq_one.mp ((block_card w).trans hw)
  obtain ⟨m,hm⟩ := Finset.card_eq_one.mp ((block_card t).trans ht)
  let σ : Fin 5 → Fin 5 := ![i,j,k,l,m]
  have hσ : Function.Bijective σ := by
    apply Function.Surjective.bijective_of_finite
    intro x
    have hx : (31 : ℕ).testBit x.val := by fin_cases x <;> decide
    rw [← hall] at hx
    simp only [Nat.testBit_or, Bool.or_eq_true, ← mem_block, hij, hk, hl, hm,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((h | h) | h) | h) | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
    · exact ⟨4, h.symm⟩
  have U (x : Fin 5) : u.testBit (σ x).val ↔ x = 0 ∨ x = 1 := by
    rw [← mem_block, hij, Finset.mem_insert, Finset.mem_singleton]
    change σ x = σ 0 ∨ σ x = σ 1 ↔ _
    simp only [hσ.injective.eq_iff]
  have V (x : Fin 5) : v.testBit (σ x).val ↔ x = 2 := by
    rw [← mem_block, hk, Finset.mem_singleton]
    exact hσ.injective.eq_iff (a := x) (b := 2)
  have W (x : Fin 5) : w.testBit (σ x).val ↔ x = 3 := by
    rw [← mem_block, hl, Finset.mem_singleton]
    exact hσ.injective.eq_iff (a := x) (b := 3)
  have T (x : Fin 5) : t.testBit (σ x).val ↔ x = 4 := by
    rw [← mem_block, hm, Finset.mem_singleton]
    exact hσ.injective.eq_iff (a := x) (b := 4)
  obtain ⟨d,hd⟩ := switched ha
  obtain ⟨e,he⟩ := switched hb
  obtain ⟨f,hf⟩ := switched hc
  refine ⟨σ, fun x => switchAt s (σ x), d, e, f, hσ, ?_, ?_, ?_⟩
  · intro x
    rw [hd]
    fin_cases x <;> simp [entrySign, Nat.testBit_or, U, W]
  · intro x
    rw [he]
    fin_cases x <;> simp [entrySign, Nat.testBit_or, U, V]
  · intro x
    rw [hf]
    fin_cases x <;> simp [entrySign, Nat.testBit_or, V, W, T]

end QubitSettings.Five.Cuts
