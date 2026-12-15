import OrderPath

namespace OrderCover
open Finset
variable {α : Type*} [DecidableEq α]

/-- Edge budget for preparing every prefix and every first label. -/
def startBill (p : ℕ) : ℕ :=
  ∑ r ∈ range (p+1), (p.choose r) * (r * (r+1) - 1)

def halfBill (p k : ℕ) := startBill p + chainCount p 0 * (2 ^ k - 1)

omit [DecidableEq α] in
theorem start_count (V : Finset α) :
    (∑ S ∈ V.powerset, (S.card * (S.card + 1) - 1)) = startBill V.card := by
  rw [sum_powerset,startBill]
  apply sum_congr rfl
  intro i _
  exact sum_powersetCard i V (fun n => n * (n+1) - 1)

private theorem bill_one (P R B : List α) (nd : P.Nodup) :
    (P.toFinset.biUnion fun x => trace (seed P R B x) (entry P x)).card ≤
      P.length * (P.length + 1) - 1 := by
  by_cases h : P = []
  · simp [h]
  obtain ⟨x,t,e⟩ := List.exists_cons_of_ne_nil
    (show P.reverse ≠ [] by simpa)
  apply card_biUnion_le.trans
  apply Nat.le_sub_one_of_lt
  have hi : ∀ a ∈ P.toFinset, (trace (seed P R B a) (entry P a)).card ≤ P.length + 1 := by
    intro a _
    apply (trace_bound ..).trans
    rw [entry]
    split <;> simp
  have lt : ∃ a ∈ P.toFinset, (trace (seed P R B a) (entry P a)).card < P.length + 1 := by
    refine ⟨x, List.mem_toFinset.mpr (List.mem_reverse.mp (by simp [e])),?_⟩
    apply lt_of_le_of_lt (trace_bound ..)
    rw [entry,ite_eq_left (by simp [e]),List.length_reverse]
    exact Nat.lt_succ_self _
  have hlt := sum_lt_sum hi lt
  rw [sum_const,List.toFinset_card_of_nodup nd] at hlt
  exact hlt

/-- A simple witness uses a permutation of V and allows only its
first letter to appear again. -/
def simpleFrom (V : List α) (E : Finset (Edge α)) (U : Finset α) (x : α) :=
  ∃ v w : List α, v.Perm V ∧ (x :: w).toFinset = U ∧ w.Nodup ∧
    (v :: post v (x :: w)).Nodup ∧ trace v (x :: w) ⊆ E

private theorem seed_perm {P R B : List α} {x : α} (hx : x ∈ P) :
    (seed P R B x).Perm (P ++ R ++ B) := by
  rw [seed,List.append_assoc P R]
  apply List.Perm.trans _ List.perm_append_comm
  exact List.Perm.append_left _ (List.perm_append_comm.trans (List.perm_cons_erase hx).symm)

private theorem entry_shape {P R B H : List α} {x : α} (hx : x ∈ P)
    (nd : (P ++ (R ++ B)).Nodup) (hh : H.Sublist B) :
    ∃ w, entry P x ++ H = x :: w ∧ w.Nodup ∧
      (x :: w).toFinset = P.toFinset ∪ H.toFinset := by
  obtain ⟨dp,ds,ne⟩ := List.nodup_append.mp nd
  have dh := (List.nodup_append.mp ds).2.1.sublist hh
  have dn : (P.reverse ++ H).Nodup :=
    List.nodup_append.mpr ⟨List.nodup_reverse.mpr dp,dh,
      fun y hy z hz => ne y (List.mem_reverse.mp hy) z (List.mem_append_right _ (hh.subset hz))⟩
  rw [entry]
  split
  · rename_i eq
    have head : ∃ w, P.reverse ++ H = x :: w := by
      cases e : P.reverse with
      | nil => simp [e] at eq
      | cons y w => simp [e] at eq; subst y; exact ⟨w ++ H,rfl⟩
    obtain ⟨w,e⟩ := head
    exact ⟨w,e,(List.nodup_cons.mp (e ▸ dn)).2,by rw [← e];simp⟩
  · refine ⟨P.reverse ++ H,rfl,dn,?_⟩
    simp [insert_eq_of_mem (mem_union_left H.toFinset (List.mem_toFinset.mpr hx))]

/-- Pay once per active subset to reach its assigned chain, then
use one branching tree per chain. -/
theorem orientation (A B : List α) (nd : (A ++ B).Nodup) (len : 2 ≤ B.length) :
    ∃ E : Finset (Edge α), E.card ≤ halfBill A.length B.length ∧
      ∀ S ⊆ A.toFinset, ∀ x ∈ S, ∀ H : List α, H.Sublist B →
        simpleFrom (A ++ B) E (S ∪ H.toFinset) x := by
  classical
  obtain ⟨C,cap,cov⟩ := prefix_chains A
  have choosePair (S : Finset α) : ∃ P R : List α, S ⊆ A.toFinset →
      P ++ R ∈ C ∧ (P ++ R).Perm A ∧ P.toFinset = S := by
    by_cases sub : S ⊆ A.toFinset
    · obtain ⟨a,ha,pa,P,R,rfl,ps⟩ := cov S sub
      exact ⟨P,R,fun _ => ⟨ha,pa,ps⟩⟩
    exact ⟨[],[],fun h => (sub h).elim⟩
  choose P R spec using choosePair
  let row₁ := fun S : Finset α =>
    S.biUnion fun x => trace (seed (P S) (R S) B x) (entry (P S) x)
  let row₂ := fun a => tree (a ++ B) B []
  let E := A.toFinset.powerset.biUnion row₁ ∪ C.biUnion row₂
  refine ⟨E,?_,?_⟩
  · have left : (A.toFinset.powerset.biUnion row₁).card ≤ startBill A.length := by
      have cost := start_count A.toFinset
      rw [List.toFinset_card_of_nodup (List.nodup_append.mp nd).1] at cost
      rw [← cost]
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro S hS
      obtain ⟨_,pa,ps⟩ := spec S (mem_powerset.mp hS)
      have dp := (List.nodup_append.mp (pa.nodup_iff.mpr (List.nodup_append.mp nd).1)).1
      unfold row₁
      nth_rw 1 [← ps]
      have v := bill_one (P S) (R S) B dp
      rw [← List.toFinset_card_of_nodup dp,ps] at v
      simpa [ps] using v
    have right : (C.biUnion row₂).card ≤ C.card * (2^B.length-1) := by
      apply card_biUnion_le_card_mul
      intro a _
      have b := tree_size (a ++ B) B []
      simp only [List.length_nil,Nat.zero_add,Nat.mul_one] at b
      unfold row₂
      omega
    exact (card_union_le ..).trans (Nat.add_le_add left
      (right.trans (Nat.mul_le_mul_right _ cap)))
  intro S sub x hx H hh
  obtain ⟨mem,pa,ps⟩ := spec S sub
  have perm := pa.append_right B
  have d := perm.nodup_iff.mpr nd
  rw [List.append_assoc] at d
  have xp : x ∈ P S := List.mem_toFinset.mp (ps.symm ▸ hx)
  obtain ⟨w,ew,dw,s⟩ := entry_shape xp d hh
  refine ⟨_,w,(seed_perm xp).trans perm,by rw [s,ps],dw,?_,?_⟩
  · rw [← ew]
    exact chain_simple len xp d hh
  rw [← ew,trace_append, enter xp d]
  apply union_subset
  · exact Subset.trans (subset_biUnion_of_mem (fun z => trace (seed (P S) (R S) B z) (entry (P S) z)) hx)
      ((subset_biUnion_of_mem row₁ (mem_powerset.mpr sub)).trans subset_union_left)
  · have ht := trace_tree (P S ++ R S ++ B) [] hh
    rw [List.append_nil] at ht
    rw [← List.append_assoc]
    exact ht.trans ((subset_biUnion_of_mem row₂ mem).trans subset_union_right)

end OrderCover

#print axioms OrderCover.startBill
#print axioms OrderCover.halfBill
#print axioms OrderCover.start_count
#print axioms OrderCover.simpleFrom
#print axioms OrderCover.orientation
