import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import QubitMeasurements.CutSix.Tables

namespace CutSix

/-- the cut `S_m ⊆ {0,…,5}` with code `m < 32`; it never contains `0` -/
def cutSet (m : ℕ) (i : Fin 6) : Bool := (2 * m).testBit i

/-- total weight of `W` across the cut `S` (ordered pairs) -/
noncomputable def cutVal (S : Fin 6 → Bool) (W : Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ i, ∑ j, if S i = S j then 0 else W i j

/-- hypermetric functionals -/
structure Hyp (D : Fin 6 → Fin 6 → ℝ) : Prop where
  diag : ∀ i, D i i = 0
  symm : ∀ i j, D i j = D j i
  hyp : ∀ b : Fin 6 → ℤ, ∑ i, b i = 1 → ∑ i, ∑ j, (b i : ℝ) * b j * D i j ≤ 0

noncomputable def pair (W D : Fin 6 → Fin 6 → ℝ) : ℝ := ∑ i, ∑ j, W i j * D i j

/-- the claim attached to a set `T` of tight cuts -/
def Claim (T : ℕ → Prop) : Prop :=
  ∀ D W : Fin 6 → Fin 6 → ℝ, Hyp D → (∀ m < 32, 0 ≤ cutVal (cutSet m) W) →
    (∀ m < 32, T m → cutVal (cutSet m) W = 0) → 0 ≤ pair W D

lemma cutVal_perm (S S' : Fin 6 → Bool) (σ : Equiv.Perm (Fin 6)) (W : Fin 6 → Fin 6 → ℝ)
    (h : ∀ i j, (S' (σ i) = S' (σ j)) ↔ (S i = S j)) :
    cutVal S (fun i j => W (σ i) (σ j)) = cutVal S' W := by
  unfold cutVal
  rw [← Equiv.sum_comp σ (fun i => ∑ j, if S' i = S' j then (0 : ℝ) else W i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ (fun j => if S' (σ i) = S' j then (0 : ℝ) else W (σ i) j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h i j]

lemma pair_perm (σ : Equiv.Perm (Fin 6)) (W D : Fin 6 → Fin 6 → ℝ) :
    pair (fun i j => W (σ i) (σ j)) (fun i j => D (σ i) (σ j)) = pair W D := by
  unfold pair
  rw [← Equiv.sum_comp σ (fun i => ∑ j, W i j * D i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp σ (fun j => W (σ i) j * D (σ i) j)

lemma Hyp.perm {D : Fin 6 → Fin 6 → ℝ} (hD : Hyp D) (σ : Equiv.Perm (Fin 6)) :
    Hyp (fun i j => D (σ i) (σ j)) where
  diag i := hD.diag _
  symm i j := hD.symm _ _
  hyp b hb := by
    have h := hD.hyp (fun i => b (σ.symm i)) (by rw [Equiv.sum_comp σ.symm b]; exact hb)
    rw [← Equiv.sum_comp σ] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ (fun j => ((b (σ.symm (σ i)) : ℤ) : ℝ) * (b (σ.symm j) : ℤ) * D (σ i) j)]
    simp

/-- the facet matrix `-b bᵀ` -/
def facet (b : Fin 6 → ℤ) (i j : Fin 6) : ℝ := -((b i : ℝ) * b j)

/-- the sum of `b` over a cut -/
def bsum (b : Fin 6 → ℤ) (S : Fin 6 → Bool) : ℤ := ∑ i, if S i then b i else 0

lemma cutVal_facet {b : Fin 6 → ℤ} (hb : ∑ i, b i = 1) (S : Fin 6 → Bool) :
    cutVal S (facet b) = 2 * ((bsum b S * (bsum b S - 1) : ℤ) : ℝ) := by
  have h1 : (bsum b S : ℤ) - 1 = -∑ i, if S i then 0 else b i := by
    rw [← hb, bsum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h1]
  unfold bsum cutVal facet
  push_cast
  have h2 : ∀ i j, (if S i = S j then (0 : ℝ) else -((b i : ℝ) * b j))
      = -((if S i then (b i : ℝ) else 0) * (if S j then 0 else (b j : ℝ)))
        - ((if S i then 0 else (b i : ℝ)) * (if S j then (b j : ℝ) else 0)) := by
    intro i j
    cases S i <;> cases S j <;> simp
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul_sum]
  ring

lemma cutVal_sub (S : Fin 6 → Bool) (W F : Fin 6 → Fin 6 → ℝ) (t : ℝ) :
    cutVal S (fun i j => W i j - t * F i j) = cutVal S W - t * cutVal S F := by
  unfold cutVal
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma pair_sub (W F D : Fin 6 → Fin 6 → ℝ) (t : ℝ) :
    pair (fun i j => W i j - t * F i j) D = pair W D - t * pair F D := by
  unfold pair
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- one reduction step: subtract the largest multiple of a facet -/
lemma step {T : ℕ → Prop} {b : Fin 6 → ℤ} (hb : ∑ i, b i = 1)
    (hT : ∀ m < 32, T m → bsum b (cutSet m) * (bsum b (cutSet m) - 1) = 0)
    (hne : ∃ m < 32, bsum b (cutSet m) * (bsum b (cutSet m) - 1) ≠ 0)
    (hch : ∀ m < 32, bsum b (cutSet m) * (bsum b (cutSet m) - 1) ≠ 0 →
      Claim (fun m' => T m' ∨ m' = m)) : Claim T := by
  intro D W hD hW hz
  set v : ℕ → ℤ := fun m => bsum b (cutSet m) * (bsum b (cutSet m) - 1) with hv
  have hv0 : ∀ m, 0 ≤ v m := by
    intro m
    simp only [hv]
    rcases le_or_gt (bsum b (cutSet m)) 0 with h | h
    · nlinarith
    · nlinarith
  have hF : ∀ m, cutVal (cutSet m) (facet b) = 2 * (v m : ℝ) := fun m => cutVal_facet hb _
  let A := (Finset.range 32).filter fun m => v m ≠ 0
  have hA : A.Nonempty := by
    obtain ⟨m, hm, h⟩ := hne
    exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, h⟩⟩
  obtain ⟨m0, hm0, hmin⟩ := A.exists_min_image
    (fun m => cutVal (cutSet m) W / (2 * (v m : ℝ))) hA
  obtain ⟨hm0r, hm0v⟩ := Finset.mem_filter.1 hm0
  rw [Finset.mem_range] at hm0r
  have hpos : ∀ m, v m ≠ 0 → (0 : ℝ) < 2 * (v m : ℝ) := by
    intro m h
    have : 0 < v m := lt_of_le_of_ne (hv0 m) (Ne.symm h)
    have : (0 : ℝ) < v m := by exact_mod_cast this
    linarith
  set t := cutVal (cutSet m0) W / (2 * (v m0 : ℝ)) with ht
  have ht0 : 0 ≤ t := div_nonneg (hW _ hm0r) (hpos _ hm0v).le
  have hcut : ∀ m, cutVal (cutSet m) (fun i j => W i j - t * facet b i j)
      = cutVal (cutSet m) W - t * (2 * (v m : ℝ)) := by
    intro m; rw [cutVal_sub, hF]
  have key := hch m0 hm0r hm0v D (fun i j => W i j - t * facet b i j) hD ?_ ?_
  · rw [pair_sub] at key
    have hfd : 0 ≤ pair (facet b) D := by
      have := hD.hyp b hb
      unfold pair facet
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
    have := mul_nonneg ht0 hfd
    linarith
  · intro m hm
    rw [hcut]
    by_cases h : v m = 0
    · rw [h]; simpa using hW m hm
    · have := hmin m (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, h⟩)
      rw [le_div_iff₀ (hpos m h)] at this
      linarith
  · intro m hm hTm
    rw [hcut]
    rcases hTm with hTm | rfl
    · have h : v m = 0 := hT m hm hTm
      rw [h, hz m hm hTm]; simp
    · rw [ht, div_mul_cancel₀ _ (hpos _ hm0v).ne', sub_self]

/-- weakening + relabelling -/
lemma Claim.of_perm {T T' : ℕ → Prop} (σ : Equiv.Perm (Fin 6)) (img : ℕ → ℕ)
    (himg : ∀ m < 32, T m → img m < 32 ∧ T' (img m) ∧
      ∀ i j, (cutSet (img m) (σ i) = cutSet (img m) (σ j)) ↔ (cutSet m i = cutSet m j))
    (hall : ∀ m < 32, ∃ m' < 32,
      ∀ i j, (cutSet m' (σ i) = cutSet m' (σ j)) ↔ (cutSet m i = cutSet m j))
    (h : Claim T) : Claim T' := by
  intro D W hD hW hz
  rw [← pair_perm σ]
  refine h _ _ (hD.perm σ) ?_ ?_
  · intro m hm
    obtain ⟨m', hm', he⟩ := hall m hm
    rw [cutVal_perm _ _ σ W he]
    exact hW _ hm'
  · intro m hm hTm
    obtain ⟨h1, h2, h3⟩ := himg m hm hTm
    rw [cutVal_perm _ _ σ W h3]
    exact hz _ h1 h2

/-- positivity closure: a balanced nonnegative identity between cuts -/
lemma Claim.of_identity {T : ℕ → Prop} (P N : ℕ → ℕ)
    (hN : ∀ m < 32, N m ≠ 0 → T m)
    (hid : ∀ i j : Fin 6, ∑ m ∈ Finset.range 32, (if cutSet m i = cutSet m j then 0 else P m)
      = ∑ m ∈ Finset.range 32, (if cutSet m i = cutSet m j then 0 else N m))
    (h : Claim (fun m => T m ∨ P m ≠ 0)) : Claim T := by
  intro D W hD hW hz
  refine h D W hD hW ?_
  have hsum : ∀ Q : ℕ → ℕ, ∑ m ∈ Finset.range 32, (Q m : ℝ) * cutVal (cutSet m) W
      = ∑ i, ∑ j, ((∑ m ∈ Finset.range 32,
          (if cutSet m i = cutSet m j then 0 else Q m) : ℕ) : ℝ) * W i j := by
    intro Q
    unfold cutVal
    simp only [Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  have hNz : ∑ m ∈ Finset.range 32, (N m : ℝ) * cutVal (cutSet m) W = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases h0 : N m = 0
    · simp [h0]
    · rw [hz m (Finset.mem_range.1 hm) (hN m (Finset.mem_range.1 hm) h0), mul_zero]
  have hPz : ∑ m ∈ Finset.range 32, (P m : ℝ) * cutVal (cutSet m) W = 0 := by
    rw [hsum P, ← hNz, hsum N]
    simp only [hid]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun m hm =>
    mul_nonneg (Nat.cast_nonneg _) (hW m (Finset.mem_range.1 hm)))] at hPz
  rintro m hm (hT | hP)
  · exact hz m hm hT
  · exact (mul_eq_zero.1 (hPz m (Finset.mem_range.2 hm))).resolve_left (by exact_mod_cast hP)

/-- all cuts zero: nothing is left -/
lemma Claim.of_all {T : ℕ → Prop} (hT : ∀ m < 32, 1 ≤ m → T m) : Claim T := by
  intro D W hD _ hz
  have hs : ∀ m < 32, cutVal (cutSet m) W = 0 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | h
    · unfold cutVal; simp [cutSet]
    · exact hz m hm (hT m hm h)
  have anti : ∀ i j : Fin 6, i < j → W i j + W j i = 0 := by
    have hc : ∀ m < 32, (∑ i : Fin 6, ∑ j : Fin 6,
        if (2 * m).testBit i = (2 * m).testBit j then 0 else W i j) = 0 := hs
    simp only [Fin.sum_univ_six] at hc
    have a1 := hc 1 (by norm_num)
    have a2 := hc 2 (by norm_num)
    have a3 := hc 4 (by norm_num)
    have a4 := hc 8 (by norm_num)
    have a5 := hc 16 (by norm_num)
    have b12 := hc 3 (by norm_num)
    have b13 := hc 5 (by norm_num)
    have b14 := hc 9 (by norm_num)
    have b15 := hc 17 (by norm_num)
    have b23 := hc 6 (by norm_num)
    have b24 := hc 10 (by norm_num)
    have b25 := hc 18 (by norm_num)
    have b34 := hc 12 (by norm_num)
    have b35 := hc 20 (by norm_num)
    have b45 := hc 24 (by norm_num)
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow] at a1 a2 a3 a4 a5 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)
  have hp : pair W D = 0 := by
    have hd := hD.diag
    have hsy := hD.symm
    unfold pair
    simp only [Fin.sum_univ_six, hd]
    rw [hsy 1 0, hsy 2 0, hsy 3 0, hsy 4 0, hsy 5 0, hsy 2 1, hsy 3 1, hsy 4 1, hsy 5 1,
      hsy 3 2, hsy 4 2, hsy 5 2, hsy 4 3, hsy 5 3, hsy 5 4]
    linear_combination D 0 1 * anti 0 1 (by decide) + D 0 2 * anti 0 2 (by decide)
      + D 0 3 * anti 0 3 (by decide) + D 0 4 * anti 0 4 (by decide) + D 0 5 * anti 0 5 (by decide)
      + D 1 2 * anti 1 2 (by decide) + D 1 3 * anti 1 3 (by decide) + D 1 4 * anti 1 4 (by decide)
      + D 1 5 * anti 1 5 (by decide) + D 2 3 * anti 2 3 (by decide) + D 2 4 * anti 2 4 (by decide)
      + D 2 5 * anti 2 5 (by decide) + D 3 4 * anti 3 4 (by decide) + D 3 5 * anti 3 5 (by decide)
      + D 4 5 * anti 4 5 (by decide)
  exact hp.ge


/-! ### The checker.  Raw `Nat` operations, so that the kernel evaluates them with GMP. -/

/-- `m`-th bit of a mask -/
def tb (T m : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight T m) 2) 1

/-- six-bit digit -/
def dig (X s : ℕ) : ℕ := Nat.mod (Nat.shiftRight X (Nat.mul 6 s)) 64

noncomputable def allTo (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun k ih => cond (f k) ih false) n

noncomputable def sumTo (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k ih => Nat.add (f k) ih) n

def mask (k : ℕ) : ℕ := Nat.mod (Nat.shiftRight maskTab (Nat.mul 32 k)) 0x100000000
def zmask (q : ℕ) : ℕ := Nat.mod (Nat.shiftRight zTab (Nat.mul 32 q)) 0x100000000
def img (p m : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight imgTab (Nat.add (Nat.mul 160 p) (Nat.mul 5 m))) 32
def vrow (s : ℕ) : ℕ := Nat.mod (Nat.shiftRight vTab (Nat.mul 432 s)) (Nat.pow 2 432)

/-- one term of the packed identity -/
def term (X s : ℕ) : ℕ := cond (Nat.beq (dig X s) 0) 0 (Nat.mul (dig X s) (vrow s))

/-- identity check: `∑ P_s V_s = ∑ N_s V_s`, and `N` is supported in `T` -/
noncomputable def identOK (T P N : ℕ) : Bool :=
  cond (allTo 32 fun s => cond (tb T s) true (Nat.beq (dig N s) 0))
    (Nat.beq (sumTo 32 (term P)) (sumTo 32 (term N))) false

/-- child check: the relabelled mask of state `j` is contained in `T ∪ supp P` -/
noncomputable def childOK (T P j p : ℕ) : Bool :=
  allTo 32 fun s => cond (tb (mask j) s)
    (cond (tb T (img p s)) true (cond (Nat.beq (dig P (img p s)) 0) false true)) true

noncomputable def edgeOK' (k T j p P N : ℕ) : Bool :=
  cond (Nat.blt j k) (cond (Nat.blt p nPerm) (cond (identOK T P N) (childOK T P j p) false) false)
    false

noncomputable def edgeOK (k T e : ℕ) : Bool :=
  edgeOK' k T (Nat.mod e 2048) (Nat.mod (Nat.shiftRight e 11) 1024)
    (Nat.mod (Nat.shiftRight e 21) (Nat.pow 2 192)) (Nat.shiftRight e 213)

/-- run through the cuts `n-1, …, 0`, consuming one edge for each cut outside `Z` -/
noncomputable def edgesOK (k T Z : ℕ) (n : ℕ) : List ℕ → Bool :=
  Nat.rec (fun _ => true) (fun m ih es => cond (tb Z m) (ih es)
    (List.rec false (fun e es' _ => cond (edgeOK k (Nat.lor T (Nat.pow 2 m)) e) (ih es') false) es)) n

noncomputable def stateOK (k : ℕ) (r : List ℕ) : Bool :=
  List.rec false (fun q es _ => cond (Nat.blt q nB)
    (cond (Nat.beq (Nat.land (mask k) (zmask q)) (mask k)) (edgesOK k (mask k) (zmask q) 32 es) false)
    false) r

noncomputable def chunkOK (k : ℕ) (l : List (List ℕ)) : Bool :=
  List.rec (fun _ => true) (fun r _ ih k => cond (stateOK k r) (ih (Nat.succ k)) false) l k

end CutSix
