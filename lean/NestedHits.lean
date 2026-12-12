import NestedBalls
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-! An incidence average chooses well-separated points while retaining a quarter of the remaining large sets. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


variable [Fintype X] {d : Metric X} {w : X → Finset X} {A : Finset X} {F : Finset (Finset X)}

def Large (F : Finset (Finset X)) := ∀ U ∈ F, Fintype.card X ≤ U.card * 2

theorem quarter (S : Finset X) (ne : F.Nonempty)
    (many : ∀ U ∈ F, Fintype.card X ≤ 4 * (S ∩ U).card) (mx : 0 < Fintype.card X) :
    ∃ x ∈ S, F.card ≤ 4 * (F.filter (fun U => x ∈ U)).card := by
  obtain ⟨T,ht⟩ := ne
  have sn : S.Nonempty := card_pos.mp (by
    have := many T ht
    have := card_le_card (show S ∩ T ⊆ S from inter_subset_left)
    omega)
  let count := fun x => (F.filter (fun U => x ∈ U)).card
  obtain ⟨x,hx,m⟩ := S.exists_max_image count sn
  have eq : ∑ U ∈ F, (S ∩ U).card = ∑ z ∈ S, count z := by
    calc
      _ = ∑ U ∈ F, ∑ z ∈ S, if z ∈ U then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro U _
        rw [← sum_filter]
        have := show S.filter (fun z => z ∈ U) = S ∩ U by ext; simp
        simp [this]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        rw [← sum_filter]
        simp [count]
  refine ⟨x,hx,?_⟩
  apply Nat.le_of_mul_le_mul_right _ mx
  calc
    _ = ∑ _ ∈ F, Fintype.card X := by simp
    _ ≤ ∑ U ∈ F, 4 * (S ∩ U).card := sum_le_sum many
    _ = 4 * ∑ z ∈ S, count z := by rw [← mul_sum,eq]
    _ ≤ 4 * ∑ _ ∈ S, count x := Nat.mul_le_mul_left 4 (sum_le_sum m)
    _ = 4 * count x * S.card := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_univ S)

def FarSet (d : Metric X) (L : ℕ) (A : Finset X) :=
  ∀ x ∈ A, ∀ z ∈ A, x ≠ z → L ≤ d.d x z

theorem assemble (step : Steps d L w) (deg : ∀ x, (w x).card ≤ m)
    (pos : 0 < L) (hm : 0 < m) (mx : 0 < Fintype.card X)
    (plenty : 8*q*m^L ≤ Fintype.card X)
    (bad : Finset X) (few : 8*bad.card ≤ Fintype.card X) (ne : F.Nonempty)
    (many : Large F) (n : ℕ) (hn : n ≤ q) :
    ∃ A : Finset X, A.card = n ∧ (∀ x ∈ A, x ∉ bad) ∧ FarSet d L A ∧
      F.card ≤ 4^n * (F.filter (fun U => A ⊆ U)).card := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp,by simp [FarSet],by simp⟩
  | succ n ih =>
    obtain ⟨A,ha,good,far,hits⟩ := ih (by omega)
    let J := F.filter (fun U => A ⊆ U)
    have jn : J.Nonempty := by
      by_contra no
      have z : J.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no)
      change F.card ≤ 4^n * J.card at hits
      rw [z,mul_zero] at hits
      exact (card_pos.mpr ne).not_ge hits
    let Z := A.biUnion (fun x => ball d x (L-1))
    have small : 8*Z.card ≤ Fintype.card X := by
      apply (Nat.mul_le_mul_left 8 (step.forbidden deg pos hm A)).trans
      rw [← mul_assoc,ha]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (by omega : n ≤ q))).trans plenty
    let S := univ \ (bad ∪ Z)
    have enough (U : Finset X) (hu : U ∈ J) : Fintype.card X ≤ 4 * (S ∩ U).card := by
      have b := many U (mem_filter.mp hu).1
      have a : U ⊆ S ∩ U ∪ (bad ∪ Z) := by
        intro y hy
        by_cases z : y ∈ bad ∪ Z
        · exact mem_union_right _ z
        exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,z⟩,hy⟩)
      have c := (card_le_card a).trans (card_union_le _ _)
      have d' := card_union_le bad Z
      omega
    obtain ⟨x,hx,t⟩ := quarter S jn enough mx
    have out := mem_union.not.mp (mem_sdiff.mp hx).2
    have sep (y : X) (hy : y ∈ A) : L ≤ d.d y x := by
      by_contra fail
      exact out (Or.inr (mem_biUnion.mpr ⟨y,hy,ball_mem.mpr (by omega)⟩))
    have miss : x ∉ A := by
      intro h
      have l := sep x h
      rw [d.self] at l
      omega
    refine ⟨insert x A,by rw [card_insert_of_notMem miss,ha],?_,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact fun h => out (Or.inl h)
      exact good z hz
    · intro y hy z hz nz
      rcases mem_insert.mp hy with rfl|ya <;> rcases mem_insert.mp hz with rfl|za
      · exact (nz rfl).elim
      · rw [d.sym]; exact sep _ za
      · exact sep _ ya
      exact far _ ya _ za nz
    have eq : F.filter (fun U => insert x A ⊆ U) = J.filter (fun U => x ∈ U) := by
      ext U
      simp only [J,mem_filter,insert_subset_iff]
      exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨a,b,c⟩⟩
    rw [eq,pow_succ,mul_assoc]
    exact hits.trans (Nat.mul_le_mul_left _ t)

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.Large
#print axioms ReplacementPF.Nested.quarter
#print axioms ReplacementPF.Nested.FarSet
#print axioms ReplacementPF.Nested.assemble
