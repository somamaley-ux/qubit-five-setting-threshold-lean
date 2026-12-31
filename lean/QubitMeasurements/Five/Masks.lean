import QubitMeasurements.Five.Contacts

/-!
# Triangle and pentagon supports on the five-cube

A local sign table for the positive circuit step of Maley §5.2.
At a center s the triangle agrees with s off i,j. For i=j use the
pentagon agreeing with s everywhere. Its positive set consists of
the center and its neighbors, up to overall reversal.
-/

namespace QubitSettings.Five.Cuts

local notation "S" => Fin 5 → ℤˣ

def toggle (i : Fin 5) (ε : S) (k : Fin 5) : ℤˣ :=
  if k = i then -ε k else ε k

private def stepAt (i : Fin 5) (s : ℕ) := s ^^^ (1 <<< i.val)

private lemma step_eq (i : Fin 5) (s : ℕ) :
    switchAt (stepAt i s) = toggle i (switchAt s) := by
  funext k
  have ht : ∀ i k : Fin 5, Nat.testBit (1 <<< i.val) k.val = decide (k = i) := by
    decide +kernel
  simp only [switchAt, stepAt, toggle, Nat.testBit_xor, ht]
  by_cases hk : k = i <;> cases s.testBit k.val <;> simp [hk]

private lemma index_exists (ε : S) : ∃ s : Fin 32, ε = switchAt s.val := by
  have tab : ∀ a b c d e : ℤˣ, ∃ s : Fin 32, ∀ i : Fin 5,
      ![a,b,c,d,e] i = switchAt s.val i := by decide +kernel
  obtain ⟨s, hs⟩ := tab (ε 0) (ε 1) (ε 2) (ε 3) (ε 4)
  refine ⟨s, funext fun i => ?_⟩
  rw [← hs i]
  fin_cases i <;> rfl

private def around (s : ℕ) (i j : Fin 5) : List ℕ :=
  if i = j then s :: (List.finRange 5).map (fun k => stepAt k s)
  else [s, stepAt i s, stepAt j s, stepAt i (stepAt j s)]

private def rowMask (i j : Fin 5) : ℕ :=
  if i = j then 31 else stepAt i (stepAt j 31)

private def normalAt (s : ℕ) (i j : Fin 5) : Row :=
  let u := rowMask i j
  let n := u &&& s
  ⟨u, if s.testBit u.log2 then u ^^^ n else n⟩

private lemma shift_around {i j : Fin 5} {z : ℕ} (s : ℕ)
    (h : z ∈ around 0 i j) : (s ^^^ z) ∈ around s i j := by
  by_cases hij : i = j
  · simp only [around, hij, if_true, List.mem_cons, List.mem_map] at h ⊢
    rcases h with rfl | ⟨k,hk,rfl⟩
    · exact .inl (Nat.xor_zero s)
    · exact .inr ⟨k,hk,by simp [stepAt]⟩
  · simp only [around, if_neg hij, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp [stepAt, Nat.xor_assoc]

private lemma translate (s t : ℕ) (i j : Fin 5) :
    excludes (normalAt s i j) t =
      excludes ⟨rowMask i j, if s.testBit (rowMask i j).log2 then rowMask i j else 0⟩
        (s ^^^ t) := by
  unfold excludes
  suffices he : mismatch (normalAt s i j) t =
      mismatch ⟨rowMask i j, if s.testBit (rowMask i j).log2 then rowMask i j else 0⟩
        (s ^^^ t) by rw [he]; rfl
  apply Nat.eq_of_testBit_eq
  intro k
  unfold mismatch normalAt
  cases h : s.testBit (rowMask i j).log2 <;>
    simp only [h, Bool.false_eq_true, if_false, if_true, Nat.testBit_and, Nat.testBit_xor] <;>
    cases (rowMask i j).testBit k <;> cases s.testBit k <;> cases t.testBit k <;> simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma normal_support (s : Fin 32) (i j : Fin 5) :
    normalAt s.val i j ∈ rows ∧ excludes (normalAt s.val i j) s.val ∧
    ∀ t : Fin 32, excludes (normalAt s.val i j) t.val →
      t.val ∈ around s.val i j ∨ (31 ^^^ t.val) ∈ around s.val i j := by
  have center : ∀ s : Fin 32, ∀ i j : Fin 5, let r := normalAt s.val i j
      r.support < 32 ∧ (bits 5 r.support = 3 ∨ bits 5 r.support = 5) ∧
      r.neg &&& r.support = r.neg ∧ r.neg < 1 <<< r.support.log2 ∧
      excludes (normalAt s.val i j) s.val := by decide +kernel
  have tab : ∀ i j : Fin 5, ∀ d : Bool, ∀ z : Fin 32,
      excludes ⟨rowMask i j, if d then rowMask i j else 0⟩ z.val →
      z.val ∈ around 0 i j ∨ (31 ^^^ z.val) ∈ around 0 i j := by decide +kernel
  have small : ∀ s t : Fin 32, (s.val ^^^ t.val) < 32 := by decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := center s i j
  refine ⟨mem_rows h₁ h₂ h₃ h₄, h₅, fun t ht => ?_⟩
  rw [translate] at ht
  rcases tab i j _ ⟨_, small s t⟩ ht with h | h
  · left
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using shift_around s.val h
  · right
    have hx : s.val ^^^ (31 ^^^ (s.val ^^^ t.val)) = 31 ^^^ t.val := by
      rw [← Nat.xor_assoc, Nat.xor_comm s.val 31, Nat.xor_assoc, ← Nat.xor_assoc s.val,
        Nat.xor_self, Nat.zero_xor]
    simpa only [hx] using shift_around s.val h

private lemma reverse_index (t : Fin 32) :
    switchAt (31 ^^^ t.val) = -switchAt t.val := by
  have tab : ∀ t : Fin 32, ∀ k : Fin 5, switchAt (31 ^^^ t.val) k =
      -switchAt t.val k := by decide +kernel
  exact funext (tab t)

/-- The two local alternatives supply rows of the normalized table. -/
lemma supported_row {f : S → ℝ} (he : ∀ η, f (-η) = f η)
    (ε : S) (hp : 0 < f ε)
    (h : (∀ i, 0 < f (toggle i ε)) ∨ ∃ i j, i ≠ j ∧ 0 < f (toggle i ε) ∧
      0 < f (toggle j ε) ∧ 0 < f (toggle i (toggle j ε))) :
    ∃ r ∈ rows, (∀ η, 0 ≤ slack r η) ∧ (∃ η, 0 < slack r η) ∧
      (∀ η, 0 < slack r η → 0 < f η) := by
  obtain ⟨s, rfl⟩ := index_exists ε
  have good : ∃ i j, ∀ u ∈ around s.val i j, 0 < f (switchAt u) := by
    rcases h with h | ⟨i,j,hij,hi,hj,hij'⟩
    · refine ⟨0, 0, fun u hu => ?_⟩
      simp only [around, if_true, List.mem_cons, List.mem_map] at hu
      rcases hu with rfl | ⟨k, _, rfl⟩
      · exact hp
      · rw [step_eq]; exact h k
    · refine ⟨i, j, fun u hu => ?_⟩
      simp only [around, if_neg hij, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hp
      · rw [step_eq]; exact hi
      · rw [step_eq]; exact hj
      · rw [step_eq, step_eq]; exact hij'
  obtain ⟨i, j, hg⟩ := good
  obtain ⟨hr, hpos, hsub⟩ := normal_support s i j
  refine ⟨_, hr, ?_, ⟨_, (excludes_iff _ _).mp hpos⟩, ?_⟩
  · intro η
    obtain ⟨t, rfl⟩ := index_exists η
    exact slack_nonneg hr t.val
  · intro η hη
    obtain ⟨t, rfl⟩ := index_exists η
    rcases hsub t ((excludes_iff _ _).mpr hη) with h | h
    · exact hg _ h
    · have ht := hg _ h
      rwa [reverse_index, he] at ht

end QubitSettings.Five.Cuts
