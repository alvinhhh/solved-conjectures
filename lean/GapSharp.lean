import GapFrame

namespace PackingCutoff
namespace SharpWitness

/-- Leave rank one between the two blocks of positions. -/
private def shortPos (m s : ℕ) : ℕ :=
  if s = 1 then m else if s ≤ m+1 then s-2 else s-1

private def shortFrame (m : ℕ) : Frame m (m+1) where
  pos := shortPos m
  p := fun i => if i = 0 then 0 else if i ≤ m then i+1 else 2*m+2
  q := fun i => if i = 0 then 0 else m+1+i
  stride := by omega
  bij := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨hl, hu⟩ := Set.mem_Icc.mp hs
      change shortPos m s < _
      unfold shortPos
      split <;> first | omega | split <;> omega
    · intro x hx y hy he
      obtain ⟨hxl, hxu⟩ := Set.mem_Icc.mp hx
      obtain ⟨hyl, hyu⟩ := Set.mem_Icc.mp hy
      unfold shortPos at he
      split_ifs at he <;> omega
    · intro x hx
      change x < m+(m+1) at hx
      refine ⟨if x < m then x+2 else if x = m then 1 else x+1, ?_, ?_⟩
      · rw [Set.mem_Icc]
        split_ifs <;> omega
      · unfold shortPos
        split_ifs <;> omega
  pzero := rfl
  qzero := rfl
  ptop := by simp; omega
  qtop := by simp; omega
  pinc := by
    intro i hi
    rw [ite_eq_right (show i+1 ≠ 0 by omega)]
    split_ifs <;> omega
  qinc := by
    intro i _
    rw [ite_eq_right (show i+1 ≠ 0 by omega)]
    split_ifs <;> omega
  step := by
    intro i hi hu
    unfold shortPos
    split_ifs <;> omega

theorem one (m : ℕ) (hm : 0 < m) : ∃ r, ∃ F : Frame m r, F.First 1 := by
  refine ⟨_, shortFrame m, by decide, ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩, ?_⟩
  · simp [Frame.Starts, shortFrame]
  · simp [Frame.Ends, shortFrame, show 1 ≤ m from hm]
  · intro i _
    simp [Frame.Edge, InGap, shortFrame, show 1 ≤ m from hm]
  · intro u hu hlt
    omega

/-- The longest track has t+3 ranks. The last track has a ranks. -/
private def position (a t s : ℕ) : ℕ :=
  if s < a then 3*(s-1)+2
  else if s = a then 0
  else if s = a+1 then 3*(a-1)+2
  else if s ≤ a+t+2 then 3*(s-a-1)
  else if s = a+t+3 then 1
  else if s = a+t+4 then 3*(t+2)
  else 3*(s-a-t-4)+1

private def pref (m a t i : ℕ) : ℕ :=
  if i ≤ a then i else if i ≤ a+t+2 then i+1 else if i ≤ m then i+2 else i+3

private def suff (a t i : ℕ) : ℕ :=
  if i = 0 then 0 else if i+2 ≤ a then i+1 else if i ≤ a+t then i+2 else i+3

private structure Sizes (m a t : ℕ) : Prop where
  steps : 2 ≤ t
  minSize : 3*t+4 ≤ m
  maxSize : m ≤ 3*t+6
  lastMin : m < 3*a
  lastMax : 3*a ≤ m+3

variable {m a t : ℕ}

private theorem position_bound (h : Sizes m a t) {s : ℕ} (hl : 1 ≤ s) (hu : s ≤ m+3) :
    position a t s < m+3 := by
  obtain ⟨_, _, _, _, _⟩ := h
  unfold position
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
private theorem position_inj (h : Sizes m a t) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (he : position a t x = position a t y) : x = y := by
  obtain ⟨_, _, _, _, _⟩ := h
  unfold position at he
  split_ifs at he <;> omega

private theorem position_surj (h : Sizes m a t) (x : ℕ) (hx : x < m+3) :
    ∃ s ∈ Set.Icc 1 (m+3), position a t s = x := by
  obtain ⟨_, _, _, _, _⟩ := h
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h₀ | h₁ | h₂
  · by_cases hz : x = 0
    · exact ⟨a, Set.mem_Icc.mpr (by omega), by unfold position; split_ifs <;> omega⟩
    by_cases ht : x/3 = t+2
    · exact ⟨a+t+4, Set.mem_Icc.mpr (by omega), by unfold position; split_ifs <;> omega⟩
    exact ⟨a+1+x/3, Set.mem_Icc.mpr (by omega), by unfold position; split_ifs <;> omega⟩
  · by_cases ho : x = 1
    · exact ⟨a+t+3, Set.mem_Icc.mpr (by omega), by unfold position; split_ifs <;> omega⟩
    exact ⟨a+t+4+x/3, Set.mem_Icc.mpr (by omega), by unfold position; split_ifs <;> omega⟩
  · by_cases ha : x/3+1 = a
    · exact ⟨a+1, Set.mem_Icc.mpr (by omega), by unfold position; split_ifs <;> omega⟩
    exact ⟨x/3+1, Set.mem_Icc.mpr (by omega), by unfold position; split_ifs <;> omega⟩

set_option maxHeartbeats 1000000 in
private theorem position_step (h : Sizes m a t) (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ m) :
    position a t (suff a t i) = position a t (pref m a t i) + 3 := by
  obtain ⟨_, _, _, _, _⟩ := h
  unfold suff pref
  split_ifs <;> first | omega | (unfold position; split_ifs <;> omega)

private def tracks (h : Sizes m a t) : Frame m 3 where
  pos := position a t
  p := pref m a t
  q := suff a t
  stride := by decide
  bij := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      exact position_bound h hs.1 hs.2
    · intro x hx y hy he
      exact position_inj h hx.1 hy.1 he
    · exact fun x hx => position_surj h x hx
  pzero := by simp [pref]
  qzero := rfl
  ptop := by
    obtain ⟨_, _, _, _, _⟩ := h
    unfold pref
    split_ifs <;> omega
  qtop := by
    obtain ⟨_, _, _, _, _⟩ := h
    unfold suff
    split_ifs <;> omega
  pinc := by intro i _; unfold pref; split_ifs <;> omega
  qinc := by
    intro i _
    unfold suff
    rw [ite_eq_right (show i+1 ≠ 0 by omega)]
    split_ifs <;> omega
  step := position_step h

private theorem descend (h : Sizes m a t) {i : ℕ} (hl : a < i) (hu : i ≤ a+t) :
    (tracks h).Edge i (i-1) (i+1) := by
  change i ≤ m ∧ i-1 ≤ m ∧ InGap (pref m a t) i (i+1) ∧ InGap (suff a t) (i-1) (i+1)
  obtain ⟨_, _, _, _, _⟩ := h
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold InGap pref
    split_ifs <;> omega
  · unfold InGap suff
    rw [ite_eq_right (show i-1+1 ≠ 0 by omega)]
    split_ifs <;> omega

private theorem forced (h : Sizes m a t) {i j z : ℕ} (hl : a < i) (hu : i ≤ a+t)
    (e : (tracks h).Edge i j z) : j = i-1 := by
  have d := descend h hl hu
  have hp : InGap (pref m a t) i z := e.2.2.1
  have hz : z = i+1 := by
    unfold InGap pref at hp
    split_ifs at hp <;> omega
  subst z
  exact Frame.gap_unique (tracks h).qinc e.2.1 d.2.1 e.2.2.2 d.2.2.2

private theorem below (h : Sizes m a t) {i j z : ℕ} (hi : i < a)
    (e : (tracks h).Edge i j z) : j < a := by
  have hp : z < pref m a t (i+1) := e.2.2.1.2
  have hq := ((tracks h).q_bounds (i := j) (Nat.le.step e.2.1)).1
  have hz := e.2.2.2.1
  unfold pref at hp
  split_ifs at hp <;> omega

private theorem first_tracks (h : Sizes m a t) : (tracks h).First t := by
  have ht := h.steps
  refine ⟨by omega, ⟨fun i => a+t-i, fun i => a+t-i+2, ?_, ?_, ?_⟩, ?_⟩
  · change a+t-0 ≤ m ∧ suff a t (a+t-0) + 2 ≤ suff a t (a+t-0+1)
    obtain ⟨_, _, _, _, _⟩ := h
    constructor
    · omega
    · unfold suff
      rw [ite_eq_right (show a+t-0+1 ≠ 0 by omega)]
      split_ifs <;> omega
  · change a+t-t ≤ m ∧ pref m a t (a+t-t) + 2 ≤ pref m a t (a+t-t+1)
    obtain ⟨_, _, _, _, _⟩ := h
    constructor
    · omega
    · unfold pref
      split_ifs <;> omega
  · intro i hi
    have e := descend h (i := a+t-i) (by omega) (by omega)
    rw [show a+t-i-1 = a+t-(i+1) by omega, show a+t-i+1 = a+t-(i+1)+2 by omega] at e
    exact e
  · rintro u _ hu ⟨g, z, hs, he, edges⟩
    have reach (i : ℕ) (hi : i ≤ u) : g i < a ∨ g i = a+t-i := by
      induction i with
      | zero =>
        have gap : suff a t (g 0) + 2 ≤ suff a t (g 0+1) := hs.2
        have := h.minSize
        have := h.lastMin
        unfold suff at gap
        split_ifs at gap <;> omega
      | succ i ih =>
        have e := edges i (by omega)
        rcases ih (by omega) with low | eq
        · exact Or.inl (below h low e)
        · have dj := forced h (by omega) (by omega) e
          right
          omega
    have last := reach u le_rfl
    have gap : pref m a t (g u) + 2 ≤ pref m a t (g u+1) := he.2
    unfold pref at gap
    split_ifs at gap <;> omega

/-- Rank and position tables are checked in both directions. -/
private def tableOK (m r : ℕ) (pos rankAt p q : ℕ → ℕ) : Prop :=
  0 < r ∧ p 0 = 0 ∧ q 0 = 0 ∧ p (m+1) = m+r+1 ∧ q (m+1) = m+r+1 ∧
  (∀ i : Fin (m+r), pos (i.val+1) < m+r ∧ rankAt (pos (i.val+1)) = i.val+1) ∧
  (∀ i : Fin (m+r), 1 ≤ rankAt i.val ∧ rankAt i.val ≤ m+r ∧ pos (rankAt i.val) = i.val) ∧
  (∀ i : Fin (m+1), p i.val < p (i.val+1) ∧ q i.val < q (i.val+1) ∧
    (1 ≤ i.val → pos (q i.val) = pos (p i.val) + r))

private def tableFrame {m r : ℕ} (pos rankAt p q : ℕ → ℕ)
    (ok : tableOK m r pos rankAt p q) : Frame m r where
  pos := pos
  p := p
  q := q
  stride := ok.1
  bij := by
    obtain ⟨_, _, _, _, _, left, right, _⟩ := ok
    have inv (x : ℕ) (hx : x ∈ Set.Icc 1 (m+r)) : pos x < m+r ∧ rankAt (pos x) = x := by
      obtain ⟨hl, hu⟩ := Set.mem_Icc.mp hx
      have h := left ⟨x-1, by omega⟩
      change pos (x-1+1) < m+r ∧ rankAt (pos (x-1+1)) = x-1+1 at h
      rwa [show x-1+1 = x by omega] at h
    refine ⟨fun x hx => (inv x hx).1, ?_, ?_⟩
    · intro x hx y hy he
      exact (inv x hx).2.symm.trans ((congrArg rankAt he).trans (inv y hy).2)
    · intro x hx
      have h := right ⟨x, hx⟩
      exact ⟨rankAt x, ⟨h.1, h.2.1⟩, h.2.2⟩
  pzero := ok.2.1
  qzero := ok.2.2.1
  ptop := ok.2.2.2.1
  qtop := ok.2.2.2.2.1
  pinc := fun i hi => (ok.2.2.2.2.2.2.2 ⟨i, Nat.lt_succ_of_le hi⟩).1
  qinc := fun i hi => (ok.2.2.2.2.2.2.2 ⟨i, Nat.lt_succ_of_le hi⟩).2.1
  step := fun i hl hi => (ok.2.2.2.2.2.2.2 ⟨i, Nat.lt_succ_of_le hi⟩).2.2 hl

private def entry (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- Certify all possible destinations using intersection of the two intervals. -/
private def covers {m r : ℕ} (F : Frame m r) (src dst : ℕ → Bool) : Prop :=
  ∀ i j : Fin (m+1), src i.val = true →
    F.p i.val < F.q (j.val+1) → F.q j.val < F.p (i.val+1) → dst j.val = true

private theorem follow {m r : ℕ} {F : Frame m r} {src dst : ℕ → Bool}
    {i j z : ℕ} (hc : covers F src dst) (e : F.Edge i j z) (hs : src i = true) :
    dst j = true := by
  obtain ⟨hi, hj, ⟨hp, hp'⟩, hq, hq'⟩ := e
  exact hc ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ hs
    (lt_of_le_of_lt hp hq') (lt_of_le_of_lt hq hp')

private def initial {m r : ℕ} (F : Frame m r) (i : ℕ) : Bool :=
  decide (F.q i + 2 ≤ F.q (i+1))

private def nonterminal {m r : ℕ} (F : Frame m r) (i : ℕ) : Bool :=
  decide (F.p (i+1) < F.p i + 2)

private theorem no_one {m r : ℕ} {F : Frame m r}
    (hc : covers F (initial F) (nonterminal F)) : ¬ F.Walk 1 := by
  rintro ⟨g, z, hs, he, edges⟩
  have h := follow hc (edges 0 (by decide)) (decide_eq_true hs.2)
  exact (Nat.not_lt.mpr he.2) (of_decide_eq_true h)

private theorem no_two {m r : ℕ} {F : Frame m r} {middle : ℕ → Bool}
    (ha : covers F (initial F) middle) (hb : covers F middle (nonterminal F)) :
    ¬ F.Walk 2 := by
  rintro ⟨g, z, hs, he, edges⟩
  have h := follow ha (edges 0 (by decide)) (decide_eq_true hs.2)
  have k := follow hb (edges 1 (by decide)) h
  exact (Nat.not_lt.mpr he.2) (of_decide_eq_true k)

private def frame8 : Frame 8 5 :=
  tableFrame
    (entry [0,3,0,8,1,5,2,6,10,7,11,4,12,9])
    (entry [2,4,6,1,11,5,7,9,3,13,8,10,12])
    (entry [0,1,2,4,5,6,7,9,11,14])
    (entry [0,3,5,7,8,9,10,12,13,14])
    (by unfold tableOK; decide +kernel)

private theorem first8 : frame8.First 2 := by
  refine ⟨by decide, ⟨entry [6,4,2], entry [0,8,5], ?_, ?_, ?_⟩, ?_⟩
  · unfold Frame.Starts
    decide +kernel
  · unfold Frame.Ends
    decide +kernel
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      unfold Frame.Edge InGap <;> decide +kernel
  · intro u hu hlt
    have : u = 1 := by omega
    subst u
    apply no_one
    unfold covers
    decide +kernel

private def frame9 : Frame 9 4 :=
  tableFrame
    (entry [0,1,5,2,9,0,6,4,10,8,3,12,7,11])
    (entry [5,1,3,10,7,2,6,12,9,4,8,13,11])
    (entry [0,1,2,3,5,6,7,9,10,12,14])
    (entry [0,2,4,6,7,8,9,11,12,13,14])
    (by unfold tableOK; decide +kernel)

private theorem first9 : frame9.First 2 := by
  refine ⟨by decide, ⟨entry [6,5,3], entry [0,8,6], ?_, ?_, ?_⟩, ?_⟩
  · unfold Frame.Starts
    decide +kernel
  · unfold Frame.Ends
    decide +kernel
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      unfold Frame.Edge InGap <;> decide +kernel
  · intro u hu hlt
    have : u = 1 := by omega
    subst u
    apply no_one
    unfold covers
    decide +kernel

private def frame12 : Frame 12 5 :=
  tableFrame
    (entry [0,2,7,0,12,1,5,6,10,11,3,15,16,8,4,13,9,14])
    (entry [3,5,1,10,14,6,7,2,13,16,8,9,4,15,17,11,12])
    (entry [0,1,2,3,5,6,7,8,9,10,13,14,16,18])
    (entry [0,2,4,6,7,8,9,11,12,13,15,16,17,18])
    (by unfold tableOK; decide +kernel)

private theorem first12 : frame12.First 3 := by
  refine ⟨by decide, ⟨entry [9,7,5,3], entry [0,11,8,6], ?_, ?_, ?_⟩, ?_⟩
  · unfold Frame.Starts
    decide +kernel
  · unfold Frame.Ends
    decide +kernel
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      unfold Frame.Edge InGap <;> decide +kernel
  · intro u hu hlt
    rcases (show u = 1 ∨ u = 2 by omega) with rfl | rfl
    · apply no_one
      unfold covers
      decide +kernel
    · apply no_two (middle := fun i => [0,1,4,6,7,8].contains i)
      · unfold covers
        decide +kernel
      · unfold covers
        decide +kernel

theorem large (m : ℕ) (hm : 10 ≤ m) :
    ∃ F : Frame m 3, F.First ((m+2)/3-2) := by
  let t := (m+2)/3-2
  let a := if m = 3*t+6 then t+3 else t+2
  have h : Sizes m a t := by
    unfold a t
    split <;> constructor <;> omega
  exact ⟨tracks h, first_tracks h⟩

end SharpWitness

open SharpWitness in
theorem sharp (m : ℕ) (hm : 0 < m) :
    ∃ r t, ∃ F : Frame m r, F.First t ∧
      t+2 = (if m = 8 ∨ m = 9 then 4 else if m = 12 then 5 else max 3 ((m+2)/3)) := by
  by_cases small : m ≤ 7
  · obtain ⟨r, F, hf⟩ := one m hm
    exact ⟨r, 1, F, hf, by split_ifs <;> omega⟩
  by_cases h : m = 8 ∨ m = 9
  · rcases h with rfl | rfl
    · exact ⟨_, _, frame8, first8, by decide⟩
    · exact ⟨_, _, frame9, first9, by decide⟩
  by_cases h' : m = 12
  · subst m
    exact ⟨_, _, frame12, first12, by decide⟩
  obtain ⟨F, hf⟩ := large m (by omega)
  exact ⟨3, _, F, hf, by split_ifs; omega⟩

end PackingCutoff

#print axioms PackingCutoff.SharpWitness.one
#print axioms PackingCutoff.SharpWitness.large
#print axioms PackingCutoff.sharp
