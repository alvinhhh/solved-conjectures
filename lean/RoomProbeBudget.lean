import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import RoomProbeModel

/-!
# Probe accounting

The number of probes of a run bounds the number of distinct probed entries, hence the total
number of revealed names over any set of rows, hence `h + 1` times the number of rows with
more than `h` revealed names.
-/

namespace RoomProbe

open Classical in
/-- The entries touched by the run on `I`. -/
noncomputable def probedSet {n : Nat} (I : Instance n) (T : Algo n) :
    Finset (Agent n × Agent n) :=
  Finset.univ.filter (fun q => Algo.Probed I T q.1 q.2)

theorem mem_probedSet {n : Nat} {I : Instance n} {T : Algo n} {q : Agent n × Agent n} :
    q ∈ probedSet I T ↔ Algo.Probed I T q.1 q.2 := by
  classical
  unfold probedSet
  rw [Finset.mem_filter]
  exact ⟨fun hq => hq.2, fun hq => ⟨Finset.mem_univ q, hq⟩⟩

/-- Each probe touches at most one entry. -/
theorem probedSet_card_le {n : Nat} (I : Instance n) (T : Algo n) :
    (probedSet I T).card ≤ (Algo.run I T).2 := by
  induction T with
  | out f =>
    have hempty : probedSet I (Algo.out f) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      exact mem_probedSet.mp hq
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  | rankOf a b k ih =>
    have hsub : probedSet I (Algo.rankOf a b k) ⊆
        insert (a, b) (probedSet I (k (I.rank a b))) := by
      intro q hq
      rcases (Algo.probed_rankOf I a b k q.1 q.2).mp (mem_probedSet.mp hq) with h1 | h1
      · have hqab : q = (a, b) := Prod.ext h1.1 h1.2
        rw [hqab]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_probedSet.mpr h1)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (a, b) (probedSet I (k (I.rank a b)))
    have h3 := ih (I.rank a b)
    have h4 : (Algo.run I (Algo.rankOf a b k)).2 = (Algo.run I (k (I.rank a b))).2 + 1 := rfl
    omega
  | nameAt a p k ih =>
    have hsub : probedSet I (Algo.nameAt a p k) ⊆
        insert (a, (I.rank a).symm p) (probedSet I (k ((I.rank a).symm p))) := by
      intro q hq
      rcases (Algo.probed_nameAt I a p k q.1 q.2).mp (mem_probedSet.mp hq) with h1 | h1
      · have hqab : q = (a, (I.rank a).symm p) := Prod.ext h1.1 h1.2
        rw [hqab]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_probedSet.mpr h1)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (a, (I.rank a).symm p)
      (probedSet I (k ((I.rank a).symm p)))
    have h3 := ih ((I.rank a).symm p)
    have h4 : (Algo.run I (Algo.nameAt a p k)).2 =
        (Algo.run I (k ((I.rank a).symm p))).2 + 1 := rfl
    omega

/-- The revealed names of any set of rows number at most the probed entries. -/
theorem revealed_sum_le {n : Nat} (I : Instance n) (T : Algo n) (H : Finset (Agent n)) :
    ∑ a ∈ H, (revealed (Algo.knowledge I T) a).card ≤ (probedSet I T).card := by
  have hsig := Finset.card_sigma H (fun a => revealed (Algo.knowledge I T) a)
  rw [← hsig]
  refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2)) ?_ ?_
  · intro x hx
    have hx2 := Finset.mem_sigma.mp (Finset.mem_coe.mp hx)
    obtain ⟨-, r, hr⟩ := mem_revealed.mp hx2.2
    apply Finset.mem_coe.mpr
    apply mem_probedSet.mpr
    apply Classical.byContradiction
    intro hnp
    rw [Algo.knowledge_apply, ite_eq_right hnp] at hr
    cases hr
  · intro x _ y _ hxy
    exact Sigma.ext (congrArg Prod.fst hxy) (heq_of_eq (congrArg Prod.snd hxy))

/-- Rows with more than `h` revealed names each account for at least `h + 1` probes. -/
theorem heavy_card_mul_le {n : Nat} (I : Instance n) (T : Algo n) (h : Nat) :
    (Finset.univ.filter
      (fun a => h < (revealed (Algo.knowledge I T) a).card)).card * (h + 1) ≤
      (Algo.run I T).2 := by
  have h1 :
      (Finset.univ.filter
        (fun a => h < (revealed (Algo.knowledge I T) a).card)).card * (h + 1) ≤
        ∑ a ∈ Finset.univ.filter (fun a => h < (revealed (Algo.knowledge I T) a).card),
          (revealed (Algo.knowledge I T) a).card :=
    Finset.card_nsmul_le_sum
    (Finset.univ.filter (fun a => h < (revealed (Algo.knowledge I T) a).card))
    (fun a => (revealed (Algo.knowledge I T) a).card) (h + 1)
    (fun a ha => (Finset.mem_filter.mp ha).2)
  exact Nat.le_trans (Nat.le_trans h1 (revealed_sum_le I T _)) (probedSet_card_le I T)

end RoomProbe

#print axioms RoomProbe.probedSet
#print axioms RoomProbe.mem_probedSet
#print axioms RoomProbe.probedSet_card_le
#print axioms RoomProbe.revealed_sum_le
#print axioms RoomProbe.heavy_card_mul_le
