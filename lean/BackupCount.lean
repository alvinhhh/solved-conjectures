import BackupGame
import Mathlib.Tactic.Ring

/-! Counting safe openings and pairs of escape routes. -/
namespace Backup
open Finset
variable {V I : Type} {G : SimpleGraph V} {k : ℕ}

theorem uncovered (S : Finset I) (F : Finset V) (b : ℕ) (risk : I → V → Prop)
    (budget : S.card*b < F.card)
    (local_bound : ∀ a ∈ S, ∃ B : Finset V, B.card ≤ b ∧ ∀ w ∈ F, risk a w → w ∈ B) :
    ∃ w ∈ F, ∀ a ∈ S, ¬ risk a w := by
  classical
  let R (a : I) := F.filter (risk a)
  have bound : (S.biUnion R).card ≤ S.card*b := by
    apply card_biUnion_le_card_mul
    intro a ha
    obtain ⟨B, hB, hf⟩ := local_bound a ha
    refine (card_le_card (show R a ⊆ B from ?_)).trans hB
    intro w hw
    exact hf w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  obtain ⟨w, hw, hz⟩ := exists_mem_notMem_of_card_lt_card (bound.trans_lt budget)
  exact ⟨w, hw, fun a ha h => hz (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hw, h⟩⟩)⟩

theorem Shelter.opening (H : Shelter G k) (S : Finset I) (p : I → V)
    (small : S.card < 2*k) :
    ∃ v ∈ H.points, ∀ j ∈ S, ¬Near G (p j) v := by
  apply uncovered S H.points (2*k) (fun j v => Near G (p j) v) _ (fun j _ => H.start (p j))
  calc
    _ < 2*k*(2*k) := Nat.mul_lt_mul_of_pos_right small (by omega)
    _ = 4*k*k := by ring
    _ ≤ _ := H.many

theorem Shelter.thin (H : Shelter G k) {v : V} (hv : v ∈ H.points)
    (S : Finset I) (q : I → V) (small : S.card < 2*k) :
    ∃ i, ∀ a ∈ S, H.zone v i (q a) → ∀ j ∈ S, H.zone v i (q j) → a = j := by
  classical
  let A (i : Fin k) := S.filter (fun a => H.zone v i (q a))
  have dis : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint A := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    exact hij (H.disjoint v hv i j (q a) (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have sub : univ.biUnion A ⊆ S := by
    intro a ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hi).1
  have sum := (card_le_card sub).trans_lt small
  rw [card_biUnion dis] at sum
  have ex : ∃ i, (A i).card ≤ 1 := by
    by_contra! h
    have m : (∑ _i : Fin k, 2) ≤ ∑ i, (A i).card :=
      sum_le_sum fun i _ => h i
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at m
    omega
  obtain ⟨i, hi⟩ := ex
  exact ⟨i, fun a ha h j hj g => card_le_one.mp hi a (mem_filter.mpr ⟨ha,h⟩)
    j (mem_filter.mpr ⟨hj,g⟩)⟩

theorem Shelter.branch (H : Shelter G k) {v : V} (hv : v ∈ H.points)
    (S : Finset I) (q : I → V) (small : S.card < 2*k) (i : Fin k)
    (away : ∀ j ∈ S, q j ≠ v)
    (light : ∀ j ∈ S, H.zone v i (q j) →
      Near G (q j) (H.line v i) ∧ q j ≠ H.line v i) :
    ∃ w ∈ H.points, Threat G v w ∧ ∀ j ∈ S, ¬ Threat G (q j) w := by
  obtain ⟨F,hF,sub,edge,cap⟩ := H.routes v hv i
  obtain ⟨w,hw,free⟩ := uncovered S F 2 (fun j w => Threat G (q j) w) (by omega)
    (fun j hj => cap (q j) (away j hj) (light j hj))
  exact ⟨w,sub hw,edge w hw,free⟩

theorem Shelter.exit (H : Shelter G k) {v : V} (hv : v ∈ H.points)
    (S : Finset I) (q : I → V) (small : S.card < 2*k) (i : Fin k)
    (away : ∀ j ∈ S, q j ≠ H.line v i) :
    ∃ w ∈ H.points, Near G (H.line v i) w ∧ ∀ j ∈ S, ¬ Near G (q j) w := by
  classical
  obtain ⟨F,hF,sub,edge,cap⟩ := H.exits v hv i
  obtain ⟨w,hw,free⟩ := uncovered S F 1 (fun j w => Near G (q j) w) (by omega) (by
    intro j hj
    refine ⟨F.filter (Near G (q j)), card_le_one.mpr ?_, fun a ha h =>
      mem_filter.mpr ⟨ha,h⟩⟩
    intro a ha b hb
    exact cap (q j) (away j hj) a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  exact ⟨w,sub hw,edge w hw,free⟩

end Backup

#print axioms Backup.uncovered
#print axioms Backup.Shelter.opening
#print axioms Backup.Shelter.thin
#print axioms Backup.Shelter.branch
#print axioms Backup.Shelter.exit
