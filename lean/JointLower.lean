import JointBudget

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {V U S : Block} {h : History} {i j : ℕ}

def empty : Bag := ⟨0,0,0⟩

def gather (h : History) (S : Block) (b : Bag) : Bag :=
  ⟨b.a + (∑ i ∈ S, if mark h i = .fresh then 1 else 0),
   b.b + (∑ i ∈ S, if mark h i = .regular then 1 else 0),
   b.c + (∑ i ∈ S, if mark h i = .light then 1 else 0)⟩

theorem gather_insert (h : History) (hn : i ∉ S) (b : Bag) :
    gather h (insert i S) b = push (mark h i) (gather h S b) := by
  cases hx : mark h i <;> simp [gather,push,sum_insert hn,hx,add_comm,add_left_comm]

theorem gather_push (h : History) (S : Block) (x : Tag) (b : Bag) :
    gather h S (push x b) = push x (gather h S b) := by
  cases x <;> simp [gather,push,add_assoc,add_comm,add_left_comm]

theorem gather_miss (h : History) (hd : Disjoint S U) (b : Bag) :
    gather (U::h) S b = gather h S b := by
  induction S using Finset.induction_on with
  | empty => simp [gather]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at hd
    rw [gather_insert _ hi,gather_insert h hi,mark_out h hd.1,ih hd.2]

def bankAt (p : Mode) (h : History) (S : Block) := bank p (gather h S empty)

theorem bank_fall (p : Mode) (h : History) (U S : Block) (b : Bag) :
    bank p (gather (U::h) S b) ≤ bank p (gather h S b) := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp [gather]
  | @insert i S hi ih =>
    rw [gather_insert _ hi,gather_insert h hi,← gather_push]
    refine (ih _).trans ?_
    rw [gather_push,mark]
    split
    · exact shift_le ..
    · exact le_rfl

theorem charge_drop (p : Mode) (h : History) (ne : i ≠ j) (hi : i ∉ S) (hj : j ∈ S)
    (hw : visits h j + 1 < cap p) :
    bill p (mark h i) (mark h j) + bankAt p ({i,j}::h) S ≤ bankAt p h (insert i S) := by
  have hd : Disjoint (S.erase j) ({i,j} : Block) := by
    simp [disjoint_insert_right,hi]
  have hh (H : History) : gather H S empty = push (mark H j) (gather H (S.erase j) empty) := by
    have ht : j ∉ S.erase j := by simp
    simpa only [insert_erase hj] using gather_insert H ht empty
  have ht : mark ({i,j}::h) j = advance (mark h j) (once (mark h i)) := by
    rw [pair_comm i,mark_pair h ne.symm]
  unfold bankAt
  rw [gather_insert _ hi,hh,ht,gather_miss _ hd,hh h]
  exact merge_le _ _ _ _ (can_wait h j hw)

theorem bank_empty (p : Mode) (h : History) : bankAt p h ∅ = 0 := by
  cases p <;> simp [bankAt,gather,empty,bank]

theorem bank_start (p : Mode) (S : Block) : bankAt p [] S = startBank p S.card := by
  simp [bankAt,gather,empty,mark,startBank]

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {p : Mode} {V U S W : Block} {h : History} {i j : ℕ}

def value (p : Mode) (V : Block) := (policy p V).load

theorem funds_one (p : Mode) (hl : Legal 2 V (U::h)) (hi : i ∈ U) :
    1 - value p V h i ≤ mass (value p V) (U::h) V - mass (value p V) h V := by
  obtain ⟨hv,hc⟩ := hl U (List.mem_cons_self ..)
  have he : mass (value p V) (U::h) V - mass (value p V) h V =
      mass (openProb p V) h U - mass (openProb p V) (U::h) U := by
    rw [mass_stay (x:=value p V) (h:=h) (H:=U::h) (S:=U)
      ((policy p V).feasible.stay h U) hv]
    simp only [mass,openProb,vac_load,value,sum_sub_distrib]
    ring
  rw [he,value,← vac_load]
  change openProb p V h i ≤ _
  rcases alone_or_pair hi hc with rfl|⟨j,ne,rfl⟩
  · have ha : openProb p V ({i}::h) i = 0 :=
      alone p _ (singleton_subset_iff.mp hv) (mem_singleton_self _)
    simp [mass,ha]
  · have hj : j ∈ ({i,j} : Block) := mem_insert_of_mem (mem_singleton_self _)
    have ha : vac (policy p V) h {i,j} ≤ openProb p V h j :=
      vac_le _ _ (singleton_subset_iff.mpr hj)
    simp only [mass,sum_pair ne,left_free p h hv ne,right_free p h hv ne]
    rw [← add_mul,odds_sum,one_mul]
    linarith only [ha]

def Paid (p : Mode) (V : Block) (h : History) (W S : Block) : Prop :=
  112 * ((W.card : ℝ) + mass (value p V) h S) + bankAt p h S ≤
    112 * mass (value p V) h V + startBank p (W.card+S.card)

theorem Paid.skip (r : Paid p V h W S) (hs : S ⊆ V) (U : Block) :
    Paid p V (U::h) W S := by
  have hb : (bankAt p (U::h) S : ℝ) ≤ bankAt p h S := by
    exact_mod_cast (bank_fall p h U S empty : bankAt p (U::h) S ≤ bankAt p h S)
  have hg := partial_gain (policy p V).feasible h U hs
  unfold Paid value at r ⊢
  linarith only [hb,hg,r]

theorem Paid.remove (r : Paid p V h W (insert i S)) (hl : Legal 2 V (U::h))
    (hi : i ∈ U) (hn : i ∉ W) (ho : i ∉ S) (hd : Disjoint S U) :
    Paid p V (U::h) (insert i W) S := by
  have hb : (bankAt p (U::h) S : ℝ) ≤ bankAt p h (insert i S) := by
    norm_cast
    rw [bankAt,bankAt,gather_insert h ho,gather_miss h hd]
    exact push_le ..
  have he : mass (value p V) (U::h) S = mass (value p V) h S :=
    sum_congr rfl fun _ ht => (policy p V).feasible.stay h U _ (disjoint_left.mp hd ht)
  have hm : mass (value p V) h (insert i S) = value p V h i + mass (value p V) h S :=
    sum_insert ho
  unfold Paid at r ⊢
  rw [hm,card_insert_of_notMem ho] at r
  rw [he,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,
    show W.card + 1 + S.card = W.card + (S.card + 1) by omega]
  linarith only [r,hb,funds_one p hl hi]

theorem Paid.merge (r : Paid p V h W (insert i S)) (hl : Legal 2 V ({i,j}::h))
    (ne : i ≠ j) (hn : i ∉ W) (ho : i ∉ S) (hj : j ∈ S)
    (hw : visits h j + 1 < cap p) (hs : S ⊆ V) :
    Paid p V ({i,j}::h) (insert i W) S := by
  have hv := (hl _ (List.mem_cons_self ..)).1
  have hi := hv (mem_insert_self ..)
  have hg := partial_gain (policy p V).feasible h {i,j} (insert_subset hi hs)
  have hb : (bill p (mark h i) (mark h j) : ℝ) + bankAt p ({i,j}::h) S ≤
      bankAt p h (insert i S) := by exact_mod_cast charge_drop p h ne ho hj hw
  have hL : Legal 2 V h := fun A hA => hl A (List.mem_cons_of_mem _ hA)
  have hp := chance_cost hL hv ne hw
  rw [openProb,vac_load] at hp
  have hm : mass (policy p V).load ({i,j}::h) (insert i S) =
      (policy p V).load ({i,j}::h) i + mass (policy p V).load ({i,j}::h) S := sum_insert ho
  rw [hm] at hg
  unfold Paid value at r ⊢
  rw [card_insert_of_notMem ho] at r
  rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,
    show W.card + 1 + S.card = W.card + (S.card + 1) by omega]
  linarith only [hb,hp,r,hg]

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {p : Mode} {V U W S : Block} {h : History}

def Live (p : Mode) (h : History) (S : Block) := ∀ i ∈ S, visits h i < cap p

theorem Live.before (r : Live p (U::h) S) : Live p h S := by
  intro i hi
  have ht := r i hi
  rw [visits] at ht
  split at ht <;> omega

theorem paid (hl : Both (cap p) 2 V h) (hm : Matching h W)
    (hs : S ⊆ V) (hd : Disjoint W S) (ha : Live p h S) : Paid p V h W S := by
  induction hm generalizing S with
  | nil => simp [Paid,bank_start,value,mass,(policy p V).feasible.start]
  | @skip h W U _ ih => exact (ih hl.prev hs hd ha.before).skip hs U
  | @edge h W U i _ hi hn ih =>
    obtain ⟨ho,hw⟩ := disjoint_insert_left.mp hd
    obtain ⟨hv,hc⟩ := hl.1 U (List.mem_cons_self ..)
    have hr : Live p h (insert i S) := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · have hg := hl.2 t
        rw [visits,ite_eq_left hi] at hg
        omega
      · exact ha.before t ht
    have hw' := ih hl.prev (insert_subset (hv hi) hs) (disjoint_insert_right.mpr ⟨hn,hw⟩) hr
    by_cases he : Disjoint S U
    · exact hw'.remove hl.1 hi hn ho he
    rcases alone_or_pair hi hc with rfl|⟨j,ne,rfl⟩
    · simp [ho] at he
    have hj : j ∈ S := by simpa [disjoint_insert_right,ho] using he
    have hj' := ha j hj
    rw [visits,ite_eq_left (mem_insert_of_mem (mem_singleton_self _))] at hj'
    exact hw'.merge hl.1 ne hn ho hj hj' hs

theorem pay_all (hl : Both (cap p) 2 V h) (hm : Matching h W) :
    112 * (W.card : ℝ) ≤
      112 * mass (policy p V).load h V + startBank p W.card := by
  have hp := paid hl hm (empty_subset V) (disjoint_empty_right W) (by simp [Live])
  simpa only [Paid,bank_empty,value,mass,sum_empty,card_empty,Nat.cast_zero,add_zero,
    Nat.add_zero] using hp

def lossTwo (n : ℕ) : ℝ := ((n/2 : ℕ) : ℝ) / 2

def lossThree (n : ℕ) : ℝ :=
  if n = 1 then 0 else ((126 * (n/4) + remainder n : ℕ) : ℝ) / 112

theorem pay_two (hl : Both 2 2 V h) (hm : Matching h W) :
    (W.card : ℝ) ≤ mass (policy .two V).load h V + lossTwo W.card := by
  have hu := pay_all (p:=.two) hl hm
  rw [start_two,Nat.cast_mul,Nat.cast_ofNat] at hu
  unfold lossTwo
  linarith only [hu]

theorem pay_three (hl : Both 3 2 V h) (hm : Matching h W) (hn : W.card ≠ 1) :
    (W.card : ℝ) ≤ mass (policy (useThree W.card) V).load h V + lossThree W.card := by
  have hu := pay_all (p:=useThree W.card) (by rwa [useThree_cap]) hm
  rw [start_three] at hu
  rw [lossThree,ite_eq_right hn]
  linarith only [hu]

end
end DegreeGap.Joint
