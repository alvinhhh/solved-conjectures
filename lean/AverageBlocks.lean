import AverageTransversal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace Transport.Average
open Finset

variable {k L t : ℕ}

private theorem of_indexed {I : Type} [Fintype I] (hk : 2 ≤ k)
    (F : I → Finset (Fin L)) (hs : ∀ a, (F a).card = k)
    (hp : ∀ {a b : I} {i j : Fin L}, i ≠ j →
      i ∈ F a → j ∈ F a → i ∈ F b → j ∈ F b → a = b) :
    ∃ P : Finset (Finset (Fin L)), Packing k P ∧ P.card = Fintype.card I := by
  classical
  have hinj : Function.Injective F := by
    intro a b hab
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < (F a).card by rw [hs]; exact hk)
    exact hp hij hi hj (hab ▸ hi) (hab ▸ hj)
  let P := univ.image F
  have size : ∀ B ∈ P, B.card = k := by
    intro B hB
    obtain ⟨a, -, rfl⟩ := mem_image.mp hB
    exact hs a
  have pair : ∀ {B C}, B ∈ P → C ∈ P → ∀ {i j : Fin L}, i ≠ j →
      i ∈ B → j ∈ B → i ∈ C → j ∈ C → B = C := by
    intro B C hB hC i j hij hi hj hi' hj'
    obtain ⟨a, -, rfl⟩ := mem_image.mp hB
    obtain ⟨b, -, rfl⟩ := mem_image.mp hC
    exact congrArg F (hp hij hi hj hi' hj')
  refine ⟨P, ⟨size, @pair, ?_⟩, card_image_of_injective _ hinj⟩
  intro i
  let S := P.filter (fun B => i ∈ B)
  have hd : (S : Set (Finset (Fin L))).PairwiseDisjoint (fun B => B.erase i) := by
    intro B hB C hC hne
    obtain ⟨hB', hi⟩ := mem_filter.mp hB
    obtain ⟨hC', hi'⟩ := mem_filter.mp hC
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact hne (pair hB' hC' (mem_erase.mp hj).1.symm hi (mem_erase.mp hj).2
      hi' (mem_erase.mp hj').2)
  have sub : S.biUnion (fun B => B.erase i) ⊆ univ.erase i := by
    intro j hj
    obtain ⟨B, -, h⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_univ _⟩
  have hcard := card_le_card sub
  rw [card_biUnion hd, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hcard
  have he : ∀ B ∈ S, (B.erase i).card = k - 1 := by
    intro B hB
    obtain ⟨h, hi⟩ := mem_filter.mp hB
    rw [card_erase_of_mem hi, size B h]
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm] at hcard
  exact hcard

section
variable [NeZero t] (e : (Fin k × ZMod t) ↪ Fin L)

private def line (p : ZMod t × ZMod t) : Fin k ↪ Fin L :=
  ⟨fun i => e (i, p.1 + (i.val : ZMod t) * p.2),
   fun _ _ h => congrArg Prod.fst (e.injective h)⟩

private def group (a : Fin k) : Fin t ↪ Fin L :=
  ⟨fun u => e (a, ZMod.finEquiv t u),
   fun _ _ h => (ZMod.finEquiv t).injective (congrArg Prod.snd (e.injective h))⟩

private theorem line_group {p : ZMod t × ZMod t} {a : Fin k}
    {B : Finset (Fin t)} {i j : Fin L}
    (hi : i ∈ univ.map (line e p)) (hj : j ∈ univ.map (line e p))
    (hi' : i ∈ B.map (group e a)) (hj' : j ∈ B.map (group e a)) : i = j := by
  obtain ⟨u, -, rfl⟩ := mem_map.mp hi
  obtain ⟨v, -, rfl⟩ := mem_map.mp hj
  obtain ⟨w, -, hw⟩ := mem_map.mp hi'
  obtain ⟨z, -, hz⟩ := mem_map.mp hj'
  have h : a = u := congrArg Prod.fst (e.injective hw)
  have h' : a = v := congrArg Prod.fst (e.injective hz)
  rw [← h, ← h']

private theorem line_line (ht : k.factorial ∣ t - 1)
    {p q : ZMod t × ZMod t} {i j : Fin L} (hij : i ≠ j)
    (hi : i ∈ univ.map (line e p)) (hj : j ∈ univ.map (line e p))
    (hi' : i ∈ univ.map (line e q)) (hj' : j ∈ univ.map (line e q)) : p = q := by
  obtain ⟨u, -, rfl⟩ := mem_map.mp hi
  obtain ⟨v, -, rfl⟩ := mem_map.mp hj
  obtain ⟨w, -, hw⟩ := mem_map.mp hi'
  obtain ⟨z, -, hz⟩ := mem_map.mp hj'
  have h : w = u := congrArg Prod.fst (e.injective hw)
  have h' : z = v := congrArg Prod.fst (e.injective hz)
  subst w z
  have huv : u ≠ v := fun huv => hij (congrArg (line e p) huv)
  exact Prod.ext_iff.mpr (transversal_unique ht huv
    (congrArg Prod.snd (e.injective hw.symm)) (congrArg Prod.snd (e.injective hz.symm)))

private theorem group_group {Q : Finset (Finset (Fin t))} (hQ : Packing k Q)
    {p q : Fin k × ↥Q} {i j : Fin L} (hij : i ≠ j)
    (hi : i ∈ p.2.val.map (group e p.1)) (hj : j ∈ p.2.val.map (group e p.1))
    (hi' : i ∈ q.2.val.map (group e q.1)) (hj' : j ∈ q.2.val.map (group e q.1)) :
    p = q := by
  rcases p with ⟨a, B⟩
  rcases q with ⟨b, C⟩
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hj
  obtain ⟨w, hw, he⟩ := mem_map.mp hi'
  obtain ⟨z, hz, he'⟩ := mem_map.mp hj'
  have h : b = a := congrArg Prod.fst (e.injective he)
  subst b
  have huv : u ≠ v := fun h => hij (congrArg (group e a) h)
  have hw' : w = u := (group e a).injective he
  have hz' : z = v := (group e a).injective he'
  subst w z
  exact Prod.ext rfl (Subtype.ext (hQ.pair B.property C.property huv hu hv hw hz))

end

theorem packing_step (hk : 2 ≤ k) [NeZero t] (ht : k.factorial ∣ t - 1)
    (hL : k * t ≤ L) {Q : Finset (Finset (Fin t))} (hQ : Packing k Q) :
    ∃ P : Finset (Finset (Fin L)), Packing k P ∧ P.card = t * t + k * Q.card := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k × ZMod t) ≤ Fintype.card (Fin L) by
      simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using hL)
  let F : (ZMod t × ZMod t) ⊕ (Fin k × ↥Q) → Finset (Fin L) :=
    Sum.elim (fun p => univ.map (line e p)) (fun p => p.2.val.map (group e p.1))
  have hs : ∀ a, (F a).card = k := by
    rintro (p | p)
    · simp [F]
    · simpa [F] using hQ.size p.2.val p.2.property
  have hp : ∀ {a b} {i j : Fin L}, i ≠ j →
      i ∈ F a → j ∈ F a → i ∈ F b → j ∈ F b → a = b := by
    rintro (p | p) (q | q) i j hij hi hj hi' hj'
    · exact congrArg Sum.inl (line_line e ht hij hi hj hi' hj')
    · exact (hij (line_group e hi hj hi' hj')).elim
    · exact (hij (line_group e hi' hj' hi hj)).elim
    · exact congrArg Sum.inr (group_group e hQ hij hi hj hi' hj')
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, ZMod.card] using of_indexed hk F hs hp

end Transport.Average
