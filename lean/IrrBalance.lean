import IrrModel
import Mathlib.Tactic

/-! Equalizing the degrees inside each clique class by moving single edges. -/
noncomputable section
open scoped Classical
open Finset
namespace Irr

/-- Replace the edge `xz` by the edge `yz`. -/
private def moved {V : Type} (G : SimpleGraph V) (x y z : V) (hyz : y ≠ z) :
    SimpleGraph V where
  Adj a b := (G.Adj a b ∧ ¬ ((a = x ∧ b = z) ∨ (a = z ∧ b = x))) ∨
    ((a = y ∧ b = z) ∨ (a = z ∧ b = y))
  symm := ⟨by
    intro a b h
    have := G.adj_comm a b
    tauto⟩
  loopless := ⟨by
    intro a h
    have := G.irrefl (v := a)
    rcases h with h | ⟨h, k⟩ | ⟨h, k⟩
    · exact this h.1
    · exact hyz (h.symm.trans k)
    · exact hyz (k.symm.trans h)⟩

private theorem arc_moved {V : Type} (G : SimpleGraph V) {x y z : V} (hyz : y ≠ z)
    (hxy : x ≠ y) (hxz : G.Adj x z) (hn : ¬ G.Adj y z) (a b : V) :
    arc (moved G x y z hyz) a b = arc G a b
      - (if b = z then (if a = x then 1 else 0) else 0)
      - (if b = x then (if a = z then 1 else 0) else 0)
      + (if b = z then (if a = y then 1 else 0) else 0)
      + (if b = y then (if a = z then 1 else 0) else 0) := by
  have hne : x ≠ z := hxz.ne
  have hzx : G.Adj z x := hxz.symm
  have hzn : ¬ G.Adj z y := fun h => hn h.symm
  unfold arc moved
  by_cases h1 : a = x
  · subst h1
    by_cases h2 : b = z
    · subst h2; simp [hxz, hxy, hne]
    · simp [h2, hxy, hne]
  · by_cases h2 : a = y
    · subst h2
      by_cases h3 : b = z
      · subst h3; simp [hn, hxy.symm, hyz]
      · simp [h3, hyz, h1]
    · by_cases h3 : a = z
      · subst h3
        by_cases h4 : b = x
        · subst h4; simp [hzx, hxy, hne]
        · by_cases h5 : b = y
          · subst h5; simp [hzn, h4, hyz]
          · simp [h1, h2, h4, h5]
      · simp [h1, h2, h3]

private theorem valence_moved {V : Type} [Fintype V] (G : SimpleGraph V) {x y z : V}
    (hyz : y ≠ z) (hxy : x ≠ y) (hxz : G.Adj x z) (hn : ¬ G.Adj y z) (a : V) :
    valence (moved G x y z hyz) a = valence G a
      - (if a = x then 1 else 0) + (if a = y then 1 else 0) := by
  unfold valence
  simp only [arc_moved G hyz hxy hxz hn, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq', mem_univ, reduceIte]
  ring

private theorem exists_private_neighbor {V : Type} [Fintype V] (G : SimpleGraph V) {x y : V}
    (h : valence G y < valence G x) : ∃ z, z ≠ y ∧ G.Adj x z ∧ ¬ G.Adj y z := by
  by_contra! hc
  refine absurd h (not_lt.mpr ?_)
  unfold valence
  rw [← Equiv.sum_comp (Equiv.swap x y) (fun z => arc G y z)]
  refine sum_le_sum fun z _ => ?_
  by_cases h1 : z = x
  · subst h1; simp [arc]
  · by_cases h2 : z = y
    · subst h2; simp [arc, G.adj_comm]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      unfold arc
      by_cases h3 : G.Adj x z
      · simp [h3, hc z h2 h3]
      · simp only [h3, reduceIte]
        split_ifs <;> norm_num

private def spread {V : Type} [Fintype V] (e : V → ℤ) (G : SimpleGraph V) : ℤ :=
  ∑ x, (valence G x - e x) ^ 2

private theorem spread_moved {V : Type} [Fintype V] (e : V → ℤ) (G : SimpleGraph V)
    {x y z : V} (hyz : y ≠ z) (hxy : x ≠ y) (hxz : G.Adj x z) (hn : ¬ G.Adj y z)
    (hx : e x < valence G x) (hy : valence G y < e y) :
    spread e (moved G x y z hyz) < spread e G := by
  have key : spread e (moved G x y z hyz) = spread e G
      + (1 - 2 * (valence G x - e x)) + (1 + 2 * (valence G y - e y)) := by
    unfold spread
    have hs : ∀ a, (valence (moved G x y z hyz) a - e a) ^ 2 = (valence G a - e a) ^ 2
        + (if a = x then 1 - 2 * (valence G a - e a) else 0)
        + (if a = y then 1 + 2 * (valence G a - e a) else 0) := by
      intro a
      rw [valence_moved G hyz hxy hxz hn a]
      by_cases h1 : a = x
      · subst h1; simp only [hxy, reduceIte]; ring
      · by_cases h2 : a = y
        · subst h2; simp only [h1, reduceIte]; ring
        · simp only [h1, h2, reduceIte]; ring
    simp only [hs, sum_add_distrib, sum_ite_eq', mem_univ, reduceIte]
  rw [key]
  linarith

private theorem balance_aux {V I : Type} [Fintype V] (C : I → Finset V) (d : I → ℤ)
    (e : V → ℤ) (he : ∀ i, ∀ x ∈ C i, e x = d i)
    (hu : ∀ x i j, x ∈ C i → x ∈ C j → i = j) (n : ℕ) :
    ∀ G : SimpleGraph V, (spread e G).toNat = n → Cliques G C →
      (∀ i, (∑ x ∈ C i, valence G x) = ((C i).card : ℤ) * d i) →
      ∃ H : SimpleGraph V, Cliques H C ∧ ∀ i, ∀ x ∈ C i, valence H x = d i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hG hc ht
  by_cases hb : ∀ i, ∀ x ∈ C i, valence G x = d i
  · exact ⟨G, hc, hb⟩
  push Not at hb
  obtain ⟨i, w, hw, hwd⟩ := hb
  have hz : ∑ x ∈ C i, (valence G x - d i) = 0 := by
    rw [sum_sub_distrib, ht i]; simp
  have hnz : ∃ x ∈ C i, valence G x - d i ≠ 0 := ⟨w, hw, sub_ne_zero.mpr hwd⟩
  obtain ⟨x, hx, hxd⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ hz hnz
  obtain ⟨y, hy, hyd⟩ := exists_neg_of_sum_zero_of_exists_nonzero _ hz hnz
  have hlt : valence G y < valence G x := by linarith
  have hxy : x ≠ y := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨z, hzy, hxz, hn⟩ := exists_private_neighbor G hlt
  have hyz : y ≠ z := hzy.symm
  have hzi : z ∉ C i := fun h => hn (hc i y hy z h hyz)
  have hlow : spread e (moved G x y z hyz) < spread e G :=
    spread_moved e G hyz hxy hxz hn (by rw [he i x hx]; linarith) (by rw [he i y hy]; linarith)
  have hpos : 0 ≤ spread e (moved G x y z hyz) := sum_nonneg fun _ _ => sq_nonneg _
  refine ih (spread e (moved G x y z hyz)).toNat (by omega) _ rfl ?_ ?_
  · intro j a ha b hb hab
    refine Or.inl ⟨hc j a ha b hb hab, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hzi (hu _ _ _ ha hx ▸ hb)
    · exact hzi (hu _ _ _ hb hx ▸ ha)
  · intro j
    have hm : x ∈ C j ↔ y ∈ C j :=
      ⟨fun h => hu _ _ _ hx h ▸ hy, fun h => hu _ _ _ hy h ▸ hx⟩
    simp only [valence_moved G hyz hxy hxz hn, sum_add_distrib, sum_sub_distrib,
      sum_ite_eq', hm, ht j]
    ring

/-- Degrees can be made constant on every class when the class totals allow it. -/
theorem balance {V I : Type} [Fintype V] (C : I → Finset V) (d : I → ℤ) (hp : Parts C)
    (G : SimpleGraph V) (hc : Cliques G C)
    (ht : ∀ i, (∑ x ∈ C i, valence G x) = ((C i).card : ℤ) * d i) :
    ∃ H : SimpleGraph V, Cliques H C ∧ ∀ i, ∀ x ∈ C i, valence H x = d i := by
  choose c _ hu using hp
  exact balance_aux C d (fun x => d (c x)) (fun i x hx => by rw [hu x i hx])
    (fun x i j hi hj => (hu x i hi).trans (hu x j hj).symm) _ G rfl hc ht

end Irr

#print axioms Irr.balance
