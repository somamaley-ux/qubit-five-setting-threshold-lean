/-
Five-setting facet reduction from Section 5.2 of Amos J. Maley,
"Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates".
-/

namespace QubitSettings.Five
namespace Cuts

/-- Coordinates are bits 0 through 4. A set bit of `neg` denotes a minus sign. -/
structure Row where
  support : Nat
  neg : Nat
  deriving DecidableEq

/-- One representative of each row modulo overall sign.
The highest bit of the support is taken positive. -/
def rows : List Row :=
  [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 31].flatMap fun u =>
    ((List.range 16).filter fun n => n &&& u == n && n < (1 <<< u.log2)).map fun n => ⟨u,n⟩

/-- Sum the low `k` bits. -/
def bits (k n : Nat) : Nat :=
  Nat.rec 0 (fun i r => r + ((n >>> i) &&& 1)) k

/-- A five-bit support of size three or five and a sign choice normalized
at its highest occupied position always occur in the list. -/
theorem mem_rows {u n : Nat} (hu : u < 32) (hw : bits 5 u = 3 ∨ bits 5 u = 5)
    (hn : n &&& u = n) (hr : n < 1 <<< u.log2) : ⟨u,n⟩ ∈ rows := by
  have hs : ∀ i : Fin 32, (bits 5 i.val = 3 ∨ bits 5 i.val = 5) →
      i.val ∈ ([7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 31] : List Nat) ∧
      1 <<< i.val.log2 ≤ 16 := by decide +kernel
  obtain ⟨hsu, hle⟩ := hs ⟨u, hu⟩ hw
  refine List.mem_flatMap.mpr ⟨u, hsu, List.mem_map.mpr ⟨n, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le hr hle), by simp [hn, hr]⟩

/-- Coordinates where the signs disagree. -/
def mismatch (a : Row) (s : Nat) : Nat := (a.neg ^^^ s) &&& a.support

/-- Signs on the support agree up to simultaneous reversal. -/
def agrees (a : Row) (s : Nat) : Bool :=
  mismatch a s == 0 || mismatch a s == a.support

/-- The dot product equals support size minus twice the number of disagreements.
The pair is excluded if the square of this value exceeds one. -/
def excludes (a : Row) (s : Nat) : Bool :=
  decide (1 < ((bits 5 a.support : Int) - 2 * bits 5 (mismatch a s)) ^ 2)

/-- Get the prescribed signs, modulo global reversal of this row. -/
def changesTo (a : Row) (flip u n : Nat) : Bool :=
  (a.support == u) && (mismatch a flip == n || mismatch a flip == u ^^^ n)

/-- Write the five positions as a doubleton and three singletons.
In that order, after switching coordinates and whole rows, the rows must
be (--0+0), (--+00), (00+--), as in (5.1). -/
def standard (a b c : Row) : Bool :=
  let u := a.support &&& b.support
  let v := b.support &&& c.support
  let w := a.support &&& c.support
  let t := 31 ^^^ (a.support ||| b.support)
  (bits 5 u == 2 && bits 5 v == 1 && bits 5 w == 1 && bits 5 t == 1) &&
  (u ||| v ||| w ||| t == 31) &&
  (List.range 16).any fun s =>
    changesTo a s (u ||| w) u && changesTo b s (u ||| v) u &&
    changesTo c s (v ||| w ||| t) (w ||| t)

/-- Recover the four groups of coordinates and the common switch in (5.1). -/
theorem standard_spec {a b c : Row} (h : standard a b c) :
    ∃ u v w t s : Nat, bits 5 u = 2 ∧ bits 5 v = 1 ∧ bits 5 w = 1 ∧ bits 5 t = 1 ∧
      u ||| v ||| w ||| t = 31 ∧ s < 16 ∧ changesTo a s (u ||| w) u ∧
      changesTo b s (u ||| v) u ∧ changesTo c s (v ||| w ||| t) (w ||| t) := by
  simp only [standard, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, ht⟩, hall⟩, s, hs, ⟨ha, hb⟩, hc⟩
  exact ⟨_, _, _, _, s, hu, hv, hw, ht, hall, hs, ha, hb, hc⟩

/-- Pack one indicator per base-32 digit. Union and intersection become
bitwise OR and AND, and reduction modulo 31 counts the set (at most 16). -/
private def pack (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i :: l => (p i).toNat ||| (pack p l <<< 5)

private theorem digit (b : Bool) (x : Nat) :
    b.toNat ||| (x <<< 5) = b.toNat + 32 * x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.shiftLeft_eq]
  change (_ || (x * 32).testBit i) = _
  cases i with
  | zero => simp only [Nat.testBit_zero]; cases b <;> simp <;> omega
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h : b.toNat / 2 = 0 := by cases b <;> decide
    have he : (b.toNat + 32 * x) / 2 = x * 32 / 2 := by have := Bool.toNat_le b; omega
    simp [h, he]

private theorem pack_count (p : Nat → Bool) (l : List Nat) (h : l.length ≤ 16) :
    pack p l % 31 = l.countP p := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    simp only [List.length_cons] at h
    specialize ih (by omega)
    rw [pack, digit, List.countP_cons]
    have := List.countP_le_length (p := p) (l := l)
    cases hh : p i <;> simp <;> omega

private theorem pack_or (p q : Nat → Bool) (l : List Nat) :
    pack p l ||| pack q l = pack (fun i => p i || q i) l := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    rw [pack, pack, pack, ← ih]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases p i <;> cases q i <;> simp <;> grind

private theorem pack_disjoint (p q r : Nat → Bool) (l : List Nat)
    (h : ∀ i ∈ l, ¬ (p i && q i && r i) = true) :
    pack p l &&& pack q l &&& pack r l = 0 := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    specialize ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hp := h i (by simp)
    rw [pack, pack, pack]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero => cases ha : p i <;> cases hb : q i <;> cases hc : r i <;> simp_all
    | succ j =>
      have hn (a : Bool) : a.toNat.testBit j.succ = false := by
        rw [Nat.testBit_succ]
        cases a <;> simp
      have hh := congrArg (fun x => Nat.testBit x (j.succ - 5)) ih
      simp only [Nat.testBit_and] at hh
      simp only [hn]
      simp at hh ⊢
      grind

private def fits (a : Row) : Nat := pack (agrees a) (List.range 16)
private def excluded (a : Row) : Nat := pack (excludes a) (List.range 16)

private def survives (a b c : Row) : Bool :=
  (a.support ||| b.support ||| c.support == 31) &&
  (fits a &&& fits b &&& fits c == 0) &&
  ((excluded a ||| excluded b ||| excluded c) % 31 ≤ 8)

private structure Entry where
  row : Row
  ok : Nat
  bad : Nat
  deriving DecidableEq

private def entry (r : Row) : Entry := ⟨r, fits r, excluded r⟩

/-- A cached evaluation of the 56 rows. `table_eq` checks all entries. -/
private def table : List Entry :=
  [⟨⟨7,0⟩,37778931864091033075713,37778931864091033075713⟩,
   ⟨⟨7,1⟩,1180591655902857134112,1180591655902857134112⟩,
   ⟨⟨7,2⟩,36894614047359501312,36894614047359501312⟩,
   ⟨⟨7,3⟩,1188950301626892288,1188950301626892288⟩,
   ⟨⟨11,0⟩,37778967891754181722113,37778967891754181722113⟩,
   ⟨⟨11,1⟩,1180592746617351700512,1180592746617351700512⟩,
   ⟨⟨11,2⟩,36893523332864934912,36893523332864934912⟩,
   ⟨⟨11,3⟩,1152922638478245888,1152922638478245888⟩,
   ⟨⟨13,0⟩,37815825351104580813825,37815825351104580813825⟩,
   ⟨⟨13,1⟩,1181744542222018183200,1181744542222018183200⟩,
   ⟨⟨13,4⟩,36063982465843200,36063982465843200⟩,
   ⟨⟨13,5⟩,1127033811763200,1127033811763200⟩,
   ⟨⟨14,0⟩,38959523483674573013025,38959523483674573013025⟩,
   ⟨⟨14,2⟩,38046409652025984000,38046409652025984000⟩,
   ⟨⟨14,4⟩,37154696960409600,37154696960409600⟩,
   ⟨⟨14,6⟩,36319317196800,36319317196800⟩,
   ⟨⟨19,0⟩,1152922604119523329,1152922604119523329⟩,
   ⟨⟨19,1⟩,36893523331824746528,36893523331824746528⟩,
   ⟨⟨19,2⟩,1180592746618391888896,1180592746618391888896⟩,
   ⟨⟨19,3⟩,37778967891788540444672,37778967891788540444672⟩,
   ⟨⟨21,0⟩,1126999418471425,1126999418471425⟩,
   ⟨⟨21,1⟩,36063981391085600,36063981391085600⟩,
   ⟨⟨21,4⟩,1181744542223092940800,1181744542223092940800⟩,
   ⟨⟨21,5⟩,37815825351138974105600,37815825351138974105600⟩,
   ⟨⟨22,0⟩,36283883716641,36283883716641⟩,
   ⟨⟨22,2⟩,37154696925840384,37154696925840384⟩,
   ⟨⟨22,4⟩,38046409652060553216,38046409652060553216⟩,
   ⟨⟨22,6⟩,38959523483710006493184,38959523483710006493184⟩,
   ⟨⟨25,0⟩,1074791425,1074791425⟩,
   ⟨⟨25,1⟩,34393325600,34393325600⟩,
   ⟨⟨25,8⟩,1181745669221436620800,1181745669221436620800⟩,
   ⟨⟨25,9⟩,37815861415085971865600,37815861415085971865600⟩,
   ⟨⟨26,0⟩,34603041,34603041⟩,
   ⟨⟨26,2⟩,35433513984,35433513984⟩,
   ⟨⟨26,8⟩,38046445935909666816,38046445935909666816⟩,
   ⟨⟨26,10⟩,38959560638371498819584,38959560638371498819584⟩,
   ⟨⟨28,0⟩,33825,33825⟩,
   ⟨⟨28,4⟩,35468083200,35468083200⟩,
   ⟨⟨28,8⟩,37190980809523200,37190980809523200⟩,
   ⟨⟨28,12⟩,38997569893326598963200,38997569893326598963200⟩,
   ⟨⟨31,0⟩,1,37778931864056674386977⟩,
   ⟨⟨31,1⟩,32,1180591655901816979489⟩,
   ⟨⟨31,2⟩,1024,36894614048399721473⟩,
   ⟨⟨31,3⟩,32768,1188950335985583136⟩,
   ⟨⟨31,4⟩,1048576,1188950302734155777⟩,
   ⟨⟨31,5⟩,33554432,36894614081720287264⟩,
   ⟨⟨31,6⟩,1073741824,1180591655937217922048⟩,
   ⟨⟨31,7⟩,34359738368,37778931864092140404736⟩,
   ⟨⟨31,8⟩,1099511627776,1154083722757144577⟩,
   ⟨⟨31,9⟩,35184372088832,36929553229395525664⟩,
   ⟨⟨31,10⟩,1125899906842624,1180628776513882293248⟩,
   ⟨⟨31,11⟩,36028797018963968,37778969052838460686336⟩,
   ⟨⟨31,12⟩,1152921504606846976,1218638031468949962752⟩,
   ⟨⟨31,13⟩,36893488147419103232,37816978307793593304064⟩,
   ⟨⟨31,14⟩,1180591620717411303424,38960677531080160444448⟩,
   ⟨⟨31,15⟩,37778931862957161709568,38996453000653370818561⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem table_eq : rows.map entry = table := by decide +kernel

private def survives' (a b c : Entry) : Bool :=
  (a.row.support ||| b.row.support ||| c.row.support == 31) &&
  (a.ok &&& b.ok &&& c.ok == 0) &&
  ((a.bad ||| b.bad ||| c.bad) % 31 ≤ 8)

private def check (a b c : Entry) : Bool :=
  !survives' a b c || standard a.row b.row c.row ||
    standard b.row c.row a.row || standard c.row a.row b.row

private noncomputable def allFrom (a b : Entry) (l : List Entry) : Bool :=
  List.rec true (fun c _ rest => check a b c && rest) l

private noncomputable def pairs (a : Entry) (l : List Entry) : Bool :=
  List.rec true (fun b bs rest => allFrom a b (b :: bs) && rest) l

private noncomputable def triples (l : List Entry) : Bool :=
  List.rec true (fun a as rest => pairs a (a :: as) && rest) l

/-- Process four first rows at a time to limit memory used by kernel reduction. -/
private theorem step {a b c d : Entry} {l : List Entry}
    (h : pairs a (a :: b :: c :: d :: l) &&
      pairs b (b :: c :: d :: l) && pairs c (c :: d :: l) && pairs d (d :: l))
    (t : triples l) : triples (a :: b :: c :: d :: l) := by
  simp only [Bool.and_eq_true] at h
  change (pairs a _ && (pairs b _ && (pairs c _ && (pairs d _ && triples l)))) = true
  simp only [Bool.and_eq_true]
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2, t⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem verified : triples table = true := by
  unfold table
  repeat (apply step; decide +kernel)
  rfl

private theorem all_sound {l : List Entry} {a b c : Entry}
    (h : allFrom a b l = true) (hc : c ∈ l) : check a b c = true := by
  induction l with
  | nil => simp at hc
  | cons r rs ih =>
    change (check a b r && allFrom a b rs) = true at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h.1
    exact ih h.2 hc'

private theorem pairs_sound {l : List Entry} {a b c : Entry}
    (h : pairs a l = true) (hb : b ∈ l) (hc : c ∈ l) :
    check a b c = true ∨ check a c b = true := by
  induction l with
  | nil => simp at hb
  | cons r rs ih =>
    change (allFrom a r (r :: rs) && pairs a rs) = true at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact .inl (all_sound h.1 hc)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact .inr (all_sound h.1 hb)
    exact ih h.2 hb' hc'

private theorem triples_sound {l : List Entry} {a b c : Entry}
    (h : triples l = true) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) :
    (check a b c = true ∨ check a c b = true) ∨
    (check b c a = true ∨ check b a c = true) ∨
    (check c a b = true ∨ check c b a = true) := by
  induction l with
  | nil => simp at ha
  | cons r rs ih =>
    change (pairs r (r :: rs) && triples rs) = true at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact .inl (pairs_sound h.1 hb hc)
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact .inr (.inl (pairs_sound h.1 hc ha))
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact .inr (.inr (pairs_sound h.1 ha hb))
    exact ih h.2 ha' hb' hc'

private theorem rotate (a b c : Row) : survives a b c = survives b c a := by
  unfold survives
  rw [Nat.or_assoc, Nat.and_assoc, Nat.or_assoc, Nat.or_comm a.support,
    Nat.and_comm (fits a), Nat.or_comm (excluded a)]

private theorem reverse (a b c : Row) : survives a b c = survives b a c := by
  unfold survives
  rw [Nat.or_comm a.support, Nat.and_comm (fits a), Nat.or_comm (excluded a)]

private theorem check_sound {a b c : Row} (h : check (entry a) (entry b) (entry c))
    (hs : survives a b c) :
    standard a b c ∨ standard b c a ∨ standard c a b := by
  change (!survives a b c || standard a b c || standard b c a || standard c a b) = true at h
  simpa [hs, or_assoc] using h

private theorem entry_mem {a : Row} (ha : a ∈ rows) : entry a ∈ table := by
  rw [← table_eq]
  exact List.mem_map_of_mem ha

/-- Finite part of Section 5.2. Duplicate rows allow families of size one
or two. Coverage, at most eight excluded pairs and incoherence force the
three-row pattern (5.1), up to permutation and sign switches. -/
theorem classification {a b c : Row} (ha : a ∈ rows) (hb : b ∈ rows) (hc : c ∈ rows)
    (cover : a.support ||| b.support ||| c.support = 31)
    (small : (List.range 16).countP (fun s =>
      excludes a s || excludes b s || excludes c s) ≤ 8)
    (incoherent : ∀ s : Nat, s < 16 → ¬ (agrees a s && agrees b s && agrees c s) = true) :
    standard a b c ∨ standard b c a ∨ standard c a b ∨
    standard a c b ∨ standard c b a ∨ standard b a c := by
  have disj : fits a &&& fits b &&& fits c = 0 :=
    pack_disjoint _ _ _ _ (fun s hs => incoherent s (List.mem_range.mp hs))
  have size : (excluded a ||| excluded b ||| excluded c) % 31 ≤ 8 := by
    unfold excluded
    rw [pack_or, pack_or, pack_count _ _ (by simp)]
    exact small
  have hs : survives a b c := by simp [survives, cover, size, disj]
  have ht : survives b a c := (reverse ..) ▸ hs
  have h₁ : survives b c a := (rotate ..) ▸ hs
  have h₂ : survives c a b := (rotate ..) ▸ h₁
  have h₃ : survives a c b := (rotate ..) ▸ ht
  have h₄ : survives c b a := (rotate ..) ▸ h₃
  rcases triples_sound verified (entry_mem ha) (entry_mem hb) (entry_mem hc) with (h|h)|(h|h)|(h|h)
  · have := check_sound h hs; grind
  · have := check_sound h h₃; grind
  · have := check_sound h h₁; grind
  · have := check_sound h ht; grind
  · have := check_sound h h₂; grind
  · have := check_sound h h₄; grind

end Cuts
end QubitSettings.Five
