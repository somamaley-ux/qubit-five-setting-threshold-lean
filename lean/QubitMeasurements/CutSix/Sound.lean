import QubitMeasurements.CutSix.Checker

namespace CutSix

lemma allTo_spec {n : ℕ} {f : ℕ → Bool} (h : allTo n f = true) : ∀ m < n, f m = true := by
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    have h' : cond (f n) (allTo n f) false = true := h
    cases hf : f n
    · rw [hf] at h'; exact absurd h' (by simp)
    · rw [hf] at h'
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | rfl
      · exact ih h' m h1
      · exact hf

lemma sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.add_comm (sumTo n f)]
    rfl

/-- uniqueness of base-`B` digits -/
lemma digits_unique {B : ℕ} : ∀ (n : ℕ) (f g : ℕ → ℕ), (∀ t < n, f t < B) → (∀ t < n, g t < B) →
    ∑ t ∈ Finset.range n, f t * B ^ t = ∑ t ∈ Finset.range n, g t * B ^ t →
    ∀ t < n, f t = g t := by
  intro n
  induction n with
  | zero => intro f g _ _ _ t ht; omega
  | succ n ih =>
    intro f g hf hg h
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0 (Nat.succ_pos n))
    have key : ∀ u : ℕ → ℕ, ∑ t ∈ Finset.range (n + 1), u t * B ^ t
        = u 0 + B * ∑ t ∈ Finset.range n, u (t + 1) * B ^ t := by
      intro u
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [key f, key g] at h
    have h0 : f 0 = g 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (Nat.succ_pos n)),
        Nat.mod_eq_of_lt (hg 0 (Nat.succ_pos n))] using this
    have h1 : ∑ t ∈ Finset.range n, f (t + 1) * B ^ t = ∑ t ∈ Finset.range n, g (t + 1) * B ^ t := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    intro t ht
    rcases t with _ | t
    · exact h0
    · exact ih (fun t => f (t + 1)) (fun t => g (t + 1)) (fun t ht => hf _ (by omega))
        (fun t ht => hg _ (by omega)) h1 t (by omega)

/-! ### Properties of the tables -/

/-- `t`-th digit of the separation vector of the cut `s` -/
def sep (s t : ℕ) : ℕ := cond (Bool.xor (tb (Nat.mul 2 s) (Nat.div t 6)) (tb (Nat.mul 2 s) (Nat.mod t 6))) 1 0

lemma vrow_table : allTo 32 (fun s =>
    Nat.beq (vrow s) (sumTo 36 fun t => Nat.mul (sep s t) (Nat.pow 4096 t))) = true := by
  decide +kernel

/-- the permutation with index `p` -/
def permFun (p : ℕ) (i : Fin 6) : Fin 6 :=
  ⟨Nat.mod (Nat.mod (Nat.shiftRight permTab (Nat.add (Nat.mul 18 p) (Nat.mul 3 i.1))) 8) 6,
    Nat.mod_lt _ (by norm_num)⟩

lemma permFun_injective : ∀ p < nPerm, ∀ i j : Fin 6, permFun p i = permFun p j → i = j := by
  decide +kernel

lemma tb_eq (T m : ℕ) : tb T m = T.testBit m := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold tb
  change Nat.beq (T >>> m % 2) 1 = _
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : T / 2 ^ m % 2 = 1
  · simp [h]
  · have : T / 2 ^ m % 2 = 0 := by omega
    rw [this]
    rfl

lemma cutSet_eq (m : ℕ) (i : Fin 6) : cutSet m i = tb (Nat.mul 2 m) i.1 := (tb_eq _ _).symm

lemma nat_eq_of_beq {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

lemma vrow_eq {s : ℕ} (hs : s < 32) : vrow s = ∑ t ∈ Finset.range 36, sep s t * 4096 ^ t := by
  have h := nat_eq_of_beq (allTo_spec vrow_table s hs)
  rw [h, sumTo_eq]
  rfl

lemma sep_eq (s : ℕ) (i j : Fin 6) :
    sep s (6 * i.1 + j.1) = if cutSet s i = cutSet s j then 0 else 1 := by
  have h1 : Nat.div (6 * i.1 + j.1) 6 = i.1 := by
    change (6 * i.1 + j.1) / 6 = i.1
    omega
  have h2 : Nat.mod (6 * i.1 + j.1) 6 = j.1 := by
    change (6 * i.1 + j.1) % 6 = j.1
    omega
  rw [sep, h1, h2, ← cutSet_eq, ← cutSet_eq]
  cases cutSet s i <;> cases cutSet s j <;> rfl

lemma sep_le (s t : ℕ) : sep s t ≤ 1 := by
  unfold sep
  cases (Bool.xor (tb (Nat.mul 2 s) (Nat.div t 6)) (tb (Nat.mul 2 s) (Nat.mod t 6))) <;> simp

lemma dig_lt (X s : ℕ) : dig X s < 64 := Nat.mod_lt _ (by norm_num)

lemma term_eq {X s : ℕ} (hs : s < 32) :
    term X s = ∑ t ∈ Finset.range 36, dig X s * sep s t * 4096 ^ t := by
  unfold term
  cases h : Nat.beq (dig X s) 0
  · change dig X s * vrow s = _
    rw [vrow_eq hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  · rw [nat_eq_of_beq h]
    simp

lemma sum_term (X : ℕ) : sumTo 32 (term X)
    = ∑ t ∈ Finset.range 36, (∑ s ∈ Finset.range 32, dig X s * sep s t) * 4096 ^ t := by
  rw [sumTo_eq, Finset.sum_congr rfl fun s hs => term_eq (Finset.mem_range.1 hs), Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]

lemma digit_bound (X t : ℕ) : ∑ s ∈ Finset.range 32, dig X s * sep s t < 4096 := by
  have : ∑ s ∈ Finset.range 32, dig X s * sep s t ≤ ∑ _s ∈ Finset.range 32, 63 := by
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := dig_lt X s
    have h2 := sep_le s t
    calc dig X s * sep s t ≤ dig X s * 1 := Nat.mul_le_mul_left _ h2
      _ ≤ 63 := by omega
  simp at this
  omega

lemma identOK_spec {T P N : ℕ} (h : identOK T P N = true) :
    (∀ m < 32, dig N m ≠ 0 → tb T m = true) ∧
    ∀ i j : Fin 6, ∑ m ∈ Finset.range 32, (if cutSet m i = cutSet m j then 0 else dig P m)
      = ∑ m ∈ Finset.range 32, (if cutSet m i = cutSet m j then 0 else dig N m) := by
  unfold identOK at h
  cases h1 : allTo 32 fun s => cond (tb T s) true (Nat.beq (dig N s) 0)
  · rw [h1] at h; exact absurd h (by simp)
  rw [h1, cond_true] at h
  have h2 : sumTo 32 (term P) = sumTo 32 (term N) := nat_eq_of_beq h
  constructor
  · intro m hm hN
    have := allTo_spec h1 m hm
    cases hT : tb T m
    · simp only [hT, cond_false] at this
      exact absurd (nat_eq_of_beq this) hN
    · rfl
  · intro i j
    rw [sum_term, sum_term] at h2
    have h3 := digits_unique 36 _ _ (fun t _ => digit_bound P t) (fun t _ => digit_bound N t) h2
      (6 * i.1 + j.1) (by omega)
    simp only [sep_eq] at h3
    have conv : ∀ X : ℕ, ∑ m ∈ Finset.range 32, (if cutSet m i = cutSet m j then 0 else dig X m)
        = ∑ s ∈ Finset.range 32, dig X s * (if cutSet s i = cutSet s j then 0 else 1) := by
      intro X
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    rw [conv, conv]
    exact h3

lemma img_table : allTo nPerm (fun p => allTo 32 fun m => allTo 6 fun i =>
    Bool.not (Bool.xor (Bool.xor (tb (Nat.mul 2 (img p m))
        (Nat.mod (Nat.mod (Nat.shiftRight permTab (Nat.add (Nat.mul 18 p) (Nat.mul 3 i))) 8) 6))
      (tb (Nat.mul 2 m) i))
      (tb (Nat.mul 2 (img p m))
        (Nat.mod (Nat.mod (Nat.shiftRight permTab (Nat.add (Nat.mul 18 p) (Nat.mul 3 0))) 8) 6))))
    = true := by
  decide +kernel

lemma img_spec {p m : ℕ} (hp : p < nPerm) (hm : m < 32) (i j : Fin 6) :
    (cutSet (img p m) (permFun p i) = cutSet (img p m) (permFun p j)) ↔
      (cutSet m i = cutSet m j) := by
  have h : ∀ k : Fin 6, Bool.xor (cutSet (img p m) (permFun p k)) (cutSet m k)
      = cutSet (img p m) (permFun p 0) := by
    intro k
    have h1 := allTo_spec (allTo_spec (allTo_spec img_table p hp) m hm) k.1 k.2
    have aux : ∀ a b : Bool, Bool.not (Bool.xor a b) = true → a = b := by decide
    rw [cutSet_eq, cutSet_eq, cutSet_eq]
    exact aux _ _ h1
  have hi := h i
  have hj := h j
  rw [← hj] at hi
  revert hi
  cases cutSet (img p m) (permFun p i) <;> cases cutSet (img p m) (permFun p j) <;>
    cases cutSet m i <;> cases cutSet m j <;> decide

/-- facet vector number `q` -/
def bvec (q : ℕ) (i : Fin 6) : ℤ :=
  ((Nat.mod (Nat.shiftRight bTab (Nat.add (Nat.mul 18 q) (Nat.mul 3 i.1))) 8 : ℕ) : ℤ) - 2

lemma bvec_spec : ∀ q < nB, ∑ i, bvec q i = 1 ∧
    (∀ m < 32, tb (zmask q) m = true →
      bsum (bvec q) (cutSet m) * (bsum (bvec q) (cutSet m) - 1) = 0) ∧
    ∃ m < 32, bsum (bvec q) (cutSet m) * (bsum (bvec q) (cutSet m) - 1) ≠ 0 := by
  decide +kernel

/-! ### Soundness of the checker -/

/-- the claim attached to a mask -/
def MClaim (T : ℕ) : Prop := Claim fun m => tb T m = true

lemma edgeOK'_sound {k T j p P N : ℕ} (h : edgeOK' k T j p P N = true)
    (ih : ∀ j < k, MClaim (mask j)) : MClaim T := by
  unfold edgeOK' at h
  cases h1 : Nat.blt j k
  · rw [h1, cond_false] at h; exact absurd h Bool.false_ne_true
  rw [h1, cond_true] at h
  cases h2 : Nat.blt p nPerm
  · rw [h2, cond_false] at h; exact absurd h Bool.false_ne_true
  rw [h2, cond_true] at h
  cases h3 : identOK T P N
  · rw [h3, cond_false] at h; exact absurd h Bool.false_ne_true
  rw [h3, cond_true] at h
  have h4 : childOK T P j p = true := h
  have hj : j < k := Nat.le_of_ble_eq_true h1
  have hp : p < nPerm := Nat.le_of_ble_eq_true h2
  obtain ⟨hN, hid⟩ := identOK_spec h3
  refine Claim.of_identity (dig P) (dig N) hN hid ?_
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective (permFun p)
    (Finite.injective_iff_bijective.1 fun a b => permFun_injective p hp a b)
  refine Claim.of_perm σ (img p) ?_ ?_ (ih j hj)
  · intro m hm hT
    refine ⟨Nat.mod_lt _ (by norm_num), ?_, img_spec hp hm⟩
    have h5 := allTo_spec h4 m hm
    simp only [hT, cond_true] at h5
    cases h6 : tb T (img p m)
    · right
      intro h7
      rw [h6, h7] at h5
      exact absurd h5 (by decide)
    · exact Or.inl rfl
  · intro m hm
    exact ⟨img p m, Nat.mod_lt _ (by norm_num), img_spec hp hm⟩

lemma tb_lor_pow (T m m' : ℕ) :
    tb (Nat.lor T (Nat.pow 2 m)) m' = true ↔ (tb T m' = true ∨ m' = m) := by
  rw [tb_eq, tb_eq]
  change (T ||| 2 ^ m).testBit m' = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff, eq_comm (a := m)]

lemma edgesOK_sound {k T Z : ℕ} (ih : ∀ j < k, MClaim (mask j)) :
    ∀ (n : ℕ) (es : List ℕ), edgesOK k T Z n es = true →
      ∀ m < n, tb Z m = true ∨ MClaim (Nat.lor T (Nat.pow 2 m)) := by
  intro n
  induction n with
  | zero => intro es _ m hm; omega
  | succ n IH =>
    intro es h m hm
    have h' : cond (tb Z n) (edgesOK k T Z n es)
      (List.rec false (fun e es' _ => cond (edgeOK k (Nat.lor T (Nat.pow 2 n)) e)
        (edgesOK k T Z n es') false) es) = true := h
    cases hZ : tb Z n
    · rw [hZ] at h'
      cases es with
      | nil => exact absurd h' (by simp)
      | cons e es' =>
        have h2 : cond (edgeOK k (Nat.lor T (Nat.pow 2 n)) e) (edgesOK k T Z n es') false = true := h'
        cases he : edgeOK k (Nat.lor T (Nat.pow 2 n)) e
        · rw [he] at h2; exact absurd h2 (by simp)
        rw [he] at h2
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | rfl
        · exact IH es' h2 m h1
        · exact Or.inr (edgeOK'_sound he ih)
    · rw [hZ] at h'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | rfl
      · exact IH es h' m h1
      · exact Or.inl hZ

lemma stateOK_sound {k : ℕ} {r : List ℕ} (h : stateOK k r = true)
    (ih : ∀ j < k, MClaim (mask j)) : MClaim (mask k) := by
  cases r with
  | nil => exact absurd h (by simp [stateOK])
  | cons q es =>
    have h' : cond (Nat.blt q nB) (cond (Nat.beq (Nat.land (mask k) (zmask q)) (mask k))
      (edgesOK k (mask k) (zmask q) 32 es) false) false = true := h
    cases h1 : Nat.blt q nB
    · rw [h1, cond_false] at h'; exact absurd h' Bool.false_ne_true
    rw [h1, cond_true] at h'
    cases h2 : Nat.beq (Nat.land (mask k) (zmask q)) (mask k)
    · rw [h2, cond_false] at h'; exact absurd h' Bool.false_ne_true
    rw [h2, cond_true] at h'
    have h3 : edgesOK k (mask k) (zmask q) 32 es = true := h'
    have hq : q < nB := Nat.le_of_ble_eq_true h1
    have hsub : mask k &&& zmask q = mask k := nat_eq_of_beq h2
    obtain ⟨hb1, hb2, hb3⟩ := bvec_spec q hq
    refine step hb1 ?_ hb3 ?_
    · intro m hm hT
      refine hb2 m hm ?_
      have hT' : (mask k).testBit m = true := by rw [← tb_eq]; exact hT
      rw [← hsub, Nat.testBit_and] at hT'
      rw [tb_eq]
      exact (Bool.and_eq_true_iff.1 hT').2
    · intro m hm hv
      rcases edgesOK_sound ih 32 es h3 m hm with hZ | hC
      · exact absurd (hb2 m hm hZ) hv
      · unfold MClaim at hC
        simpa only [tb_lor_pow] using hC

lemma chunkOK_sound : ∀ (l : List (List ℕ)) (k : ℕ), chunkOK k l = true →
    (∀ j < k, MClaim (mask j)) → ∀ j < k + l.length, MClaim (mask j) := by
  intro l
  induction l with
  | nil => intro k _ ih j hj; exact ih j hj
  | cons r l IH =>
    intro k h ih j hj
    have h' : cond (stateOK k r) (chunkOK (Nat.succ k) l) false = true := h
    cases h1 : stateOK k r
    · rw [h1] at h'; exact absurd h' (by simp)
    rw [h1] at h'
    refine IH (k + 1) h' ?_ j (by simp at hj; omega)
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | rfl
    · exact ih j h2
    · exact stateOK_sound h1 ih

/-- state `0` is the full mask -/
lemma mclaim_zero : MClaim (mask 0) := by
  refine Claim.of_all ?_
  have : ∀ m < 32, tb (mask 0) m = true := by decide +kernel
  exact fun m hm _ => this m hm

end CutSix
