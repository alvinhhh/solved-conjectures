import CubeLayerGeometry

/-! The obstruction for the marks at a full vertex and its one- and two-bit flips. -/

namespace CubeLayer

open Finset

variable {n : ℕ} {M : Marks n} {T : Targets n} {x : Vertex n}

theorem parity_rule (hs : Shape M T) (hx : Full M x) {i : Fin n}
    (hp : T i (x i) = none) {y : Vertex n} (hi : y i = x i) :
    i ∈ M y ↔ parity y = parity x := by
  obtain ⟨p, _, h⟩ := hs.1 i (x i) hp
  rw [h y hi, (h x rfl).mp (hx i)]

theorem coordinate_rule (hs : Shape M T) (hx : Full M x) {i k : Fin n}
    (hc : T i (x i) = some k) {y : Vertex n} (hi : y i = x i) :
    i ∈ M y ↔ y k = x k := by
  obtain ⟨_, v, h⟩ := hs.2 i (x i) k hc
  rw [h y hi, (h x rfl).mp (hx i)]

theorem retained (hs : Shape M T) (hx : Full M x) {i k a : Fin n}
    (hc : T i (x i) = some k) (hi : i ≠ a) (hk : k ≠ a) :
    i ∈ M (flip x a) :=
  (coordinate_rule hs hx hc (flip_other x hi)).mpr (flip_other x hk)

theorem parity_loss (hs : Shape M T) (hb : MarkBound M T) (hx : Full M x)
    {p a : Fin n} (hp : T p (x p) = none) (hpa : p ≠ a) :
    (M (flip x a)).card ≤ 1 := by
  have h := flip_other x hpa
  have hl : p ∉ M (flip x a) := fun hm =>
    parity_flip x a ((parity_rule hs hx hp h).mp hm)
  have hc := hb _ _ hl
  rw [h, hp] at hc
  exact hc

/-- Regardless of the new layer at `a`, at most one other mark survives. -/
theorem target_loss (hs : Shape M T) (hb : MarkBound M T) (hx : Full M x)
    {i a : Fin n} (hc : T i (x i) = some a) :
    ((M (flip x a)).erase a).card ≤ 1 := by
  have hi := flip_other x (hs.2 _ _ _ hc).1.symm
  have hl : i ∉ M (flip x a) := by
    intro hm
    have he := (coordinate_rule hs hx hc hi).mp hm
    rw [flip_self] at he
    exact (Bool.not_eq_self _).mp he
  have h := hb _ _ hl
  rw [hi, hc] at h
  exact h

/-- If every layer through `x` points somewhere, pick a target `a` and then
its target `b`. Every index outside this pair survives at least one of the
two flips, but together those flips allow at most two such survivors. -/
theorem exists_parity (hn : 5 ≤ n) (hs : Shape M T) (hb : MarkBound M T)
    (hx : Full M x) : ∃ p, T p (x p) = none := by
  by_contra h
  have allCoord : ∀ i, ∃ k, T i (x i) = some k := by
    intro i
    cases ht : T i (x i) with
    | none => exact (h ⟨i, ht⟩).elim
    | some k => exact ⟨k, rfl⟩
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := allCoord i
  obtain ⟨b, hb₁⟩ := allCoord a
  have hba := (hs.2 _ _ _ hb₁).1
  let s := (M (flip x a)).erase a
  let t := (M (flip x b)).erase b
  have h₁ : s.card ≤ 1 := target_loss hs hb hx ha
  have h₂ : t.card ≤ 1 := target_loss hs hb hx hb₁
  have cover : (univ : Finset (Fin n)) ⊆ insert a (insert b (s ∪ t)) := by
    intro j _
    rw [mem_insert, mem_insert, mem_union]
    by_cases ja : j = a
    · exact Or.inl ja
    by_cases jb : j = b
    · exact Or.inr (Or.inl jb)
    obtain ⟨k, hk⟩ := allCoord j
    refine Or.inr (Or.inr ?_)
    by_cases ka : k = a
    · exact Or.inr (mem_erase.mpr ⟨jb, retained hs hx hk jb (ka ▸ hba.symm)⟩)
    exact Or.inl (mem_erase.mpr ⟨ja, retained hs hx hk ja ka⟩)
  have hcard := card_le_card cover
  rw [card_univ, Fintype.card_fin] at hcard
  have h₃ := card_union_le s t
  have h₄ := card_insert_le b (s ∪ t)
  have h₅ := card_insert_le a (insert b (s ∪ t))
  omega

theorem two_retained_impossible (hs : Shape M T) (hb : MarkBound M T)
    (hx : Full M x) {p i j k l a : Fin n} (hp : T p (x p) = none)
    (hi : T i (x i) = some k) (hj : T j (x j) = some l) (hij : i ≠ j)
    (pa : p ≠ a) (ia : i ≠ a) (ka : k ≠ a) (ja : j ≠ a) (la : l ≠ a) : False :=
  hij (card_le_one_iff.mp (parity_loss hs hb hx hp pa)
    (retained hs hx hi ia ka) (retained hs hx hj ja la))

/-- With a parity layer present, the target of a coordinate layer can itself
serve either as the parity layer or as a second coordinate layer. This leaves
at most four forbidden indices for a flip, even when there is only one parity layer. -/
theorem unique_coordinate (hn : 5 ≤ n) (hs : Shape M T) (hb : MarkBound M T)
    (hx : Full M x) {i k : Fin n} (hi : T i (x i) = some k)
    {j : Fin n} (hji : j ≠ i) : T j (x j) = none := by
  obtain ⟨p, hp⟩ := exists_parity hn hs hb hx
  cases hk : T k (x k) with
  | some l =>
    obtain ⟨a, ai, ak, al, ap⟩ := outside_four hn i k l p
    exact (two_retained_impossible hs hb hx hp hi hk (hs.2 _ _ _ hi).1.symm
      ap.symm ai.symm ak.symm ak.symm al.symm).elim
  | none =>
    cases hj : T j (x j) with
    | none => rfl
    | some l =>
      obtain ⟨a, ai, ak, aj, al⟩ := outside_four hn i k j l
      exact (two_retained_impossible hs hb hx hk hi hj hji.symm
        ak.symm ai.symm ak.symm aj.symm al.symm).elim

/-- All layers through a full vertex are parity layers. In the last case
two surviving parity marks lie *outside* the target, enough also in dimension five. -/
theorem through_parity (hn : 5 ≤ n) (hs : Shape M T) (hb : MarkBound M T)
    (hx : Full M x) (i : Fin n) : T i (x i) = none := by
  cases hi : T i (x i) with
  | none => rfl
  | some k =>
    have hki := (hs.2 _ _ _ hi).1
    obtain ⟨b, bi, bk, _, _⟩ := outside_four hn i k k k
    let y := flip (flip x k) b
    have yi : y i = x i := (flip_other _ bi.symm).trans (flip_other x hki.symm)
    have yk : y k = !(x k) := (flip_other _ bk.symm).trans (flip_self x k)
    have missed : i ∉ M y := by
      intro hm
      have he := (coordinate_rule hs hx hi yi).mp hm
      rw [yk] at he
      exact (Bool.not_eq_self _).mp he
    have small := hb _ _ missed
    rw [yi, hi] at small
    have stays : ∀ j : Fin n, j ≠ i → j ≠ k → j ≠ b → j ∈ (M y).erase k := by
      intro j ji jk jb
      have yj : y j = x j := (flip_other _ jb).trans (flip_other x jk)
      have hj := unique_coordinate hn hs hb hx hi ji
      exact mem_erase.mpr ⟨jk, (parity_rule hs hx hj yj).mpr (parity_two_flips x k b)⟩
    obtain ⟨j, ji, jk, jb, _⟩ := outside_four hn i k b b
    obtain ⟨l, li, lk, lb, lj⟩ := outside_four hn i k b j
    exact (lj (card_le_one_iff.mp small (stays l li lk lb) (stays j ji jk jb))).elim

theorem at_most_two (hb : MarkBound M T) {i : Fin n} (hi : i ∉ M x) :
    (M x).card ≤ 2 := by
  have h := hb x i hi
  cases ht : T i (x i) with
  | none =>
    rw [ht] at h
    exact le_trans h (by decide : 1 ≤ 2)
  | some k =>
    rw [ht] at h
    exact ((ordinary_small_iff k _).mp h).1

theorem two_flips_full (hn : 5 ≤ n) (hs : Shape M T) (hb : MarkBound M T)
    (hx : Full M x) {a b : Fin n} (hab : a ≠ b) : Full M (flip (flip x a) b) := by
  let y := flip (flip x a) b
  have sub : (univ \ {a, b} : Finset (Fin n)) ⊆ M y := by
    intro i hi
    have h : i ≠ a ∧ i ≠ b := by simpa using hi
    have yi : y i = x i := (flip_other _ h.2).trans (flip_other x h.1)
    exact (parity_rule hs hx (through_parity hn hs hb hx i) yi).mpr (parity_two_flips x a b)
  have hc := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _), card_pair hab, card_univ, Fintype.card_fin] at hc
  intro i
  by_contra hi
  have small : (M y).card ≤ 2 := at_most_two hb hi
  omega

/-- Every side contains a full vertex of the same parity as `x`. -/
theorem full_on_side (hn : 5 ≤ n) (hs : Shape M T) (hb : MarkBound M T)
    (hx : Full M x) (i : Fin n) (b : Bool) :
    ∃ y, y i = b ∧ Full M y ∧ parity y = parity x := by
  by_cases h : b = x i
  · exact ⟨x, h.symm, hx, rfl⟩
  obtain ⟨j, ji, _, _, _⟩ := outside_four hn i i i i
  refine ⟨flip (flip x i) j, ?_, two_flips_full hn hs hb hx ji.symm, parity_two_flips _ _ _⟩
  rw [flip_other _ ji.symm, flip_self, Bool.eq_not_of_ne h]

/-- Apply the through-vertex result again on each opposite side. -/
theorem all_parity (hn : 5 ≤ n) (hs : Shape M T) (hb : MarkBound M T)
    (hx : Full M x) (i : Fin n) (b : Bool) : T i b = none := by
  obtain ⟨y, hy, hf, _⟩ := full_on_side hn hs hb hx i b
  rw [← hy]
  exact through_parity hn hs hb hf i

theorem global_parity (hn : 5 ≤ n) (hs : Shape M T) (hb : MarkBound M T)
    (hx : Full M x) (y : Vertex n) (i : Fin n) :
    i ∈ M y ↔ parity y = parity x := by
  obtain ⟨z, hz, hf, hp⟩ := full_on_side hn hs hb hx i (y i)
  rw [← hp]
  exact parity_rule hs hf (all_parity hn hs hb hx i (z i)) hz.symm

end CubeLayer

#print axioms CubeLayer.parity_rule
#print axioms CubeLayer.coordinate_rule
#print axioms CubeLayer.retained
#print axioms CubeLayer.parity_loss
#print axioms CubeLayer.target_loss
#print axioms CubeLayer.exists_parity
#print axioms CubeLayer.two_retained_impossible
#print axioms CubeLayer.unique_coordinate
#print axioms CubeLayer.through_parity
#print axioms CubeLayer.at_most_two
#print axioms CubeLayer.two_flips_full
#print axioms CubeLayer.full_on_side
#print axioms CubeLayer.all_parity
#print axioms CubeLayer.global_parity
