import SlowDefs

/-! Recoloring two disjoint independent sets in a claw-free graph. -/
namespace Slow
open Finset

/-- Vertices of `B` with at least two neighbors in `X`. -/
private noncomputable def twice {V : Type*} (G : SimpleGraph V) (B X : Finset V) : Finset V := by
  classical
  exact B.filter fun y => 2 ≤ (X.filter fun a => G.Adj y a).card

private theorem mem_twice {V : Type*} {G : SimpleGraph V} {B X : Finset V} {y : V} :
    y ∈ twice G B X ↔ y ∈ B ∧ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ G.Adj y a ∧ G.Adj y b := by
  classical
  unfold twice
  rw [mem_filter, Nat.succ_le_iff, one_lt_card]
  constructor
  · rintro ⟨h, a, ha, b, hb, hab⟩
    rw [mem_filter] at ha hb
    exact ⟨h, a, ha.1, b, hb.1, hab, ha.2, hb.2⟩
  · rintro ⟨h, a, ha, b, hb, hab, h1, h2⟩
    exact ⟨h, a, mem_filter.2 ⟨ha, h1⟩, b, mem_filter.2 ⟨hb, h2⟩, hab⟩

/-- A vertex has no three distinct neighbors in an independent set. -/
private theorem no_three {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hc : ClawFree G)
    {A : Finset V} (ha : Free G A) {y a b c : V} (h1 : a ∈ A) (h2 : b ∈ A) (h3 : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g1 : G.Adj y a) (g2 : G.Adj y b) (g3 : G.Adj y c) : False := by
  have hs : ∀ x ∈ ({a, b, c} : Finset V), x ∈ A ∧ G.Adj y x := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨h1, g1⟩
    · exact ⟨h2, g2⟩
    · exact ⟨h3, g3⟩
  have h := hc y {a, b, c} (fun u hu v hv => ha u (hs u hu).1 v (hs v hv).1)
    (fun x hx => (hs x hx).2)
  rw [card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h
  omega

/-- A maximal exchange set leaves no crossing edges. -/
private theorem exists_closed {V : Type*} [DecidableEq V] (G : SimpleGraph V) (hc : ClawFree G)
    {A B Z : Finset V} (ha : Free G A) (hz : Z ⊆ A) :
    ∃ X : Finset V, Z ⊆ X ∧ X ⊆ A ∧ X.card ≤ Z.card + (twice G B X).card ∧
      ∀ y ∈ B, ∀ a ∈ X, G.Adj y a → ∀ x ∈ A, x ∉ X → ¬ G.Adj y x := by
  classical
  obtain ⟨X, hX, hmax⟩ := exists_max_image
    (A.powerset.filter fun X => Z ⊆ X ∧ X.card ≤ Z.card + (twice G B X).card) card
    ⟨Z, mem_filter.2 ⟨mem_powerset.2 hz, Subset.refl Z, Nat.le_add_right _ _⟩⟩
  obtain ⟨hXA, hZX, hcard⟩ := mem_filter.1 hX
  rw [mem_powerset] at hXA
  refine ⟨X, hZX, hXA, hcard, fun y hy a haX hya x hxA hxX hyx => ?_⟩
  have hnot : y ∉ twice G B X := by
    intro h
    obtain ⟨-, b, hb, c, hcX, hbc, h1, h2⟩ := mem_twice.1 h
    exact no_three hc ha (hXA hb) (hXA hcX) hxA hbc (fun e => hxX (e ▸ hb))
      (fun e => hxX (e ▸ hcX)) h1 h2 hyx
  have hsub : insert y (twice G B X) ⊆ twice G B (insert x X) := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact mem_twice.2 ⟨hy, a, mem_insert_of_mem haX, x, mem_insert_self x X,
        fun e => hxX (e ▸ haX), hya, hyx⟩
    · obtain ⟨hB, b, hb, c, hcX, h⟩ := mem_twice.1 hv
      exact mem_twice.2 ⟨hB, b, mem_insert_of_mem hb, c, mem_insert_of_mem hcX, h⟩
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem hnot] at h1
  have h2 := card_insert_of_notMem hxX
  have h3 := hmax (insert x X) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hxA hXA),
    hZX.trans (subset_insert x X), by omega⟩)
  omega

private theorem free_union {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    (hs : Free G S) (ht : Free G T) (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) : Free G (S ∪ T) := by
  intro x hx y hy hxy
  rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
  · exact hs x hx y hy hxy
  · exact h x hx y hy hxy
  · exact h y hy x hx hxy.symm
  · exact ht x hx y hy hxy

theorem flip {V : Type*} [DecidableEq V] (G : SimpleGraph V) (hc : ClawFree G)
    {A B Z : Finset V} (ha : Free G A) (hb : Free G B) (hd : Disjoint A B) (hz : Z ⊆ A) :
    ∃ C D : Finset V, C ∪ D = A ∪ B ∧ Disjoint C D ∧ Free G C ∧ Free G D ∧ Z ⊆ D ∧
      D.card ≤ B.card + Z.card := by
  classical
  obtain ⟨X, hZX, hXA, hcard, hX⟩ := exists_closed G hc (B := B) ha hz
  let Y := B.filter fun y => ∃ a ∈ X, G.Adj y a
  have hYB : Y ⊆ B := filter_subset _ _
  have hY : ∀ {y}, y ∈ Y ↔ y ∈ B ∧ ∃ a ∈ X, G.Adj y a := mem_filter
  have htY : twice G B X ⊆ Y := by
    intro y hy
    obtain ⟨hB, a, haX, -, -, -, h, -⟩ := mem_twice.1 hy
    exact hY.2 ⟨hB, a, haX, h⟩
  refine ⟨(A \ X) ∪ Y, (B \ Y) ∪ X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v
    have h1 := @hXA v
    have h2 := @hYB v
    simp only [mem_union, mem_sdiff]
    tauto
  · rw [disjoint_left] at hd ⊢
    intro v
    have h0 := @hd v
    have h1 := @hXA v
    have h2 := @hYB v
    simp only [mem_union, mem_sdiff]
    tauto
  · refine free_union (fun x hx y hy => ha x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1)
      (fun x hx y hy => hb x (hYB hx) y (hYB hy)) fun x hx y hy hxy => ?_
    obtain ⟨hyB, a, haX, hya⟩ := hY.1 hy
    exact hX y hyB a haX hya x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2 hxy.symm
  · refine free_union (fun x hx y hy => hb x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1)
      (fun x hx y hy => ha x (hXA hx) y (hXA hy)) fun x hx y hy hxy => ?_
    exact (mem_sdiff.1 hx).2 (hY.2 ⟨(mem_sdiff.1 hx).1, y, hy, hxy⟩)
  · exact hZX.trans subset_union_right
  · have h1 := card_union_le (B \ Y) X
    have h2 := card_sdiff_add_card_eq_card hYB
    have h3 := card_le_card htY
    omega

end Slow

#print axioms Slow.flip
