import KnappCore
import Mathlib.Combinatorics.Matroid.IndepAxioms

namespace Knapp

variable {α : Type*} [DecidableEq α]

/-- Empty feasibility and augmentation imply accessibility for finite sets. -/
def fromAxioms (feasible : Finset α → Prop)
    (empty : feasible ∅)
    (augment : ∀ A B, feasible A → feasible B → B.card < A.card →
      ∃ e ∈ A, e ∉ B ∧ feasible (insert e B))
    (interval : ∀ A B C e, feasible A → feasible B → feasible C →
      A ⊆ B → B ⊆ C → e ∉ C → feasible (insert e A) →
      feasible (insert e C) → feasible (insert e B)) : IntervalGreedoid α where
  feasible := feasible
  empty := empty
  accessible A hA hn := by
    have hbuild : ∀ n, n ≤ A.card →
        ∃ B, feasible B ∧ B ⊆ A ∧ B.card = n := by
      intro n
      induction n with
      | zero =>
          intro _
          exact ⟨∅, empty, Finset.empty_subset _, Finset.card_empty⟩
      | succ n ih =>
          intro hle
          obtain ⟨B, hB, hBA, hcard⟩ := ih (by omega)
          obtain ⟨e, heA, heB, hext⟩ := augment A B hA hB (by omega)
          refine ⟨insert e B, hext, Finset.insert_subset heA hBA, ?_⟩
          rw [Finset.card_insert_of_notMem heB, hcard]
    obtain ⟨B, hB, hBA, hcard⟩ := hbuild (A.card - 1) (by omega)
    have hpos : 0 < A.card := Finset.card_pos.mpr hn
    obtain ⟨e, heA, heB, _⟩ := augment A B hA hB (by omega)
    have heq : insert e B = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset heA hBA) (by
        rw [Finset.card_insert_of_notMem heB, hcard]
        omega)
    refine ⟨e, heA, ?_⟩
    rw [← heq, Finset.erase_insert heB]
    exact hB
  augment := augment
  interval := interval

/-- A hereditary interval greedoid on a finite ground set determines a matroid. -/
theorem matroid_of_hereditary (G : IntervalGreedoid α) (E : Finset α)
    (hher : HereditaryOn G E) :
    ∃ M : Matroid α, M.E = (E : Set α) ∧
      ∀ I : Finset α, M.Indep (I : Set α) ↔ G.feasible I ∧ I ⊆ E := by
  let P : Finset α → Prop := fun I => G.feasible I ∧ I ⊆ E
  have hempty : P ∅ := ⟨G.empty, Finset.empty_subset _⟩
  have hsubset : ∀ ⦃I J : Finset α⦄, P J → I ⊆ J → P I := by
    intro I J hJ hIJ
    exact ⟨hher J hJ.1 hJ.2 I hIJ, hIJ.trans hJ.2⟩
  have haug : ∀ ⦃I J : Finset α⦄, P I → P J → I.card < J.card →
      ∃ e ∈ J, e ∉ I ∧ P (insert e I) := by
    intro I J hI hJ hlt
    obtain ⟨e, heJ, heI, hext⟩ := G.augment J I hJ.1 hI.1 hlt
    exact ⟨e, heJ, heI, hext, Finset.insert_subset (hJ.2 heJ) hI.2⟩
  have hground : ∀ ⦃I : Finset α⦄, P I → (I : Set α) ⊆ (E : Set α) := by
    intro I hI
    exact_mod_cast hI.2
  let N := IndepMatroid.ofFinset (E : Set α) P hempty hsubset haug hground
  refine ⟨N.matroid, rfl, ?_⟩
  intro I
  change N.Indep (I : Set α) ↔ P I
  exact IndepMatroid.ofFinset_indep (E : Set α) P hempty hsubset haug hground

#print axioms fromAxioms
#print axioms matroid_of_hereditary

end Knapp
