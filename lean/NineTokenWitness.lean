import NineTokenGraph

/-!
The witness is encoded by bit masks of subsets of the nine-point side.
The kernel checks the finite coverage tests. Only completeness of the
enumeration is needed, since extra checks would be harmless.
-/

namespace NineToken

open Finset

def decode (m : ℕ) : Block := univ.filter fun i => m.testBit i.val

def listed (s : List ℕ) : Family := (s.map decode).toFinset

theorem mem_decode {m : ℕ} {i : Fin 9} : i ∈ decode m ↔ m.testBit i.val = true := by
  simp [decode]

theorem mem_listed {m : ℕ} {s : List ℕ} (h : m ∈ s) : decode m ∈ listed s :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, h, rfl⟩)

theorem decode_subset {a b : ℕ} (h : a &&& b = a) : decode a ⊆ decode b := by
  intro i hi
  rw [mem_decode] at hi ⊢
  have hh := congrArg (fun n : ℕ => n.testBit i.val) h
  change (a &&& b).testBit i.val = a.testBit i.val at hh
  simpa [Nat.testBit_and, hi] using hh

theorem decode_insert (m : ℕ) (i : Fin 9) :
    decode (m ||| 2 ^ i.val) = insert i (decode m) := by
  ext j
  simp only [mem_decode, mem_insert, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, Fin.ext_iff]
  rw [or_comm]
  exact or_congr eq_comm Iff.rfl

def masks : ℕ → ℕ → List ℕ
  | 0, 0 => [0]
  | 0, _ + 1 => []
  | _ + 1, 0 => [0]
  | n + 1, k + 1 => masks n (k + 1) ++ (masks n k).map (fun m => m ||| 2 ^ n)

theorem masks_complete (n : ℕ) (x : Block) (hx : ∀ i ∈ x, i.val < n) :
    ∃ m ∈ masks n x.card, decode m = x := by
  induction n generalizing x with
  | zero =>
    have he : x = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero _ (hx i hi)
    subst x
    exact ⟨0, by simp [masks], by ext; simp [mem_decode]⟩
  | succ n ih =>
    cases hc : x.card with
    | zero =>
      have he := card_eq_zero.mp hc
      exact ⟨0, by simp [masks], by rw [he]; ext; simp [mem_decode]⟩
    | succ k =>
      rw [masks]
      by_cases hv : ∃ i ∈ x, i.val = n
      · obtain ⟨i, hi, hn⟩ := hv
        have lt (j : Fin 9) (hj : j ∈ x.erase i) : j.val < n := by
          obtain ⟨hne, hmem⟩ := mem_erase.mp hj
          have := hx j hmem
          have : j.val ≠ i.val := fun h => hne (Fin.ext h)
          omega
        obtain ⟨m, hm, he⟩ := ih (x.erase i) lt
        rw [card_erase_of_mem hi, hc, Nat.add_sub_cancel] at hm
        refine ⟨m ||| 2 ^ n, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨m, hm, rfl⟩)), ?_⟩
        rw [← hn, decode_insert, he, insert_erase hi]
      · have lt (i : Fin 9) (hi : i ∈ x) : i.val < n := by
          have := hx i hi
          have hne : i.val ≠ n := fun h => hv ⟨i, hi, h⟩
          omega
        obtain ⟨m, hm, he⟩ := ih x lt
        rw [hc] at hm
        exact ⟨m, List.mem_append.mpr (.inl hm), he⟩

private theorem check_all {p : Block → Prop} {f : ℕ → Bool} {k : ℕ}
    (h : (masks 9 k).all f = true) (sound : ∀ m, f m = true → p (decode m)) :
    ∀ x : Block, x.card = k → p x := by
  intro x hx
  obtain ⟨m, hm, he⟩ := masks_complete 9 x (fun i _ => i.isLt)
  rw [hx] at hm
  rw [← he]
  exact sound m (List.all_eq_true.mp h m hm)

def hasSubset (s : List ℕ) (m : ℕ) : Bool := s.any fun t => t &&& m == t

def hasSuperset (s : List ℕ) (m : ℕ) : Bool := s.any fun t => m &&& t == m

private theorem hasSubset_sound {s : List ℕ} {m : ℕ} (h : hasSubset s m = true) :
    Contains (listed s) (decode m) := by
  obtain ⟨t, ht, he⟩ := List.any_eq_true.mp h
  exact ⟨decode t, mem_listed ht, decode_subset (eq_of_beq he)⟩

private theorem hasSuperset_sound {s : List ℕ} {m : ℕ} (h : hasSuperset s m = true) :
    Inside (listed s) (decode m) := by
  obtain ⟨t, ht, he⟩ := List.any_eq_true.mp h
  exact ⟨decode t, mem_listed ht, decode_subset (eq_of_beq he)⟩

/-- Point i corresponds to the bit of weight 2^i. The two middle rows
    have hub false (a) and hub true (b), respectively. -/
def quads : List ℕ :=
  [77, 53, 149, 330, 306, 402]

def first : List ℕ :=
  [7, 67, 259, 81, 161, 42, 138, 82, 292, 324, 88, 176, 352]

def second : List ℕ :=
  [19, 41, 137, 265, 273, 14, 22, 162, 28, 100, 196, 388, 280, 168, 448]

def pairs : List ℕ :=
  [3, 257, 6, 260, 24, 40, 136, 80, 96, 160, 192]

def witness : Selection :=
  assemble (listed quads) (listed first) (listed second) (listed pairs)

private theorem listed_append (s t : List ℕ) : listed (s ++ t) = listed s ∪ listed t := by
  simp [listed]

private theorem test_quad :
    (masks 9 4).all (fun m => quads.contains m || hasSubset (first ++ second) m) = true := by
  decide +kernel

private theorem test_triple :
    (masks 9 3).all (fun m => hasSuperset quads m || hasSubset pairs m) = true := by
  decide +kernel

private theorem test_pair :
    (masks 9 2).all (fun m => pairs.contains m || hasSuperset (first ++ second) m) = true := by
  decide +kernel

theorem witness_covers :
    Covers (listed quads) (listed first) (listed second) (listed pairs) := by
  unfold Covers
  rw [← listed_append]
  refine ⟨check_all test_quad ?_, check_all test_triple ?_, check_all test_pair ?_⟩
  · intro m h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact .inl (mem_listed (List.contains_iff_mem.mp h))
    · exact .inr (hasSubset_sound h)
  · intro m h
    rw [Bool.or_eq_true] at h
    exact .inr (h.imp hasSuperset_sound hasSubset_sound)
  · intro m h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact .inl (mem_listed (List.contains_iff_mem.mp h))
    · exact .inr (hasSuperset_sound h)

theorem witness_legal :
    Legal (listed quads) (listed first) (listed second) (listed pairs) := by
  unfold Legal Uniform
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem witness_size : witness.card = 45 := by
  rw [witness, card_assemble]
  have hq : (listed quads).card = 6 := by decide +kernel
  have ha : (listed first).card = 13 := by decide +kernel
  have hb : (listed second).card = 15 := by decide +kernel
  have hg : (listed pairs).card = 11 := by decide +kernel
  rw [hq, ha, hb, hg]

theorem witness_dominates : Dominates witness :=
  dominates_iff.mpr ⟨witness_legal, witness_covers⟩

theorem upper_bound : ∃ D : Selection, Dominates D ∧ D.card = 45 :=
  ⟨witness, witness_dominates, witness_size⟩

end NineToken

#print axioms NineToken.masks_complete
#print axioms NineToken.witness_covers
#print axioms NineToken.witness_legal
#print axioms NineToken.witness_size
#print axioms NineToken.witness_dominates
#print axioms NineToken.upper_bound
