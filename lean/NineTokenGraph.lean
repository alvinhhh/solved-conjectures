import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff

/-!
Four tokens on the complete bipartite graph with parts Bool and Fin 9.
A subset of the disjoint union is stored as its two intersections with the parts.
An edge of the base graph has one endpoint in each part.
-/

namespace NineToken

open Finset
open scoped symmDiff

abbrev Hubs := Finset Bool
abbrev Block := Finset (Fin 9)
abbrev Family := Finset Block
abbrev Position := Hubs × Block
abbrev Selection := Finset Position

def Vertex (x : Position) : Prop := x.1.card + x.2.card = 4

def Adj (x y : Position) : Prop :=
  (x.1 ∆ y.1).card = 1 ∧ (x.2 ∆ y.2).card = 1

def Reached (D : Selection) (x : Position) : Prop :=
  x ∈ D ∨ ∃ y ∈ D, Adj x y

def Dominates (D : Selection) : Prop :=
  (∀ x ∈ D, Vertex x) ∧ ∀ x, Vertex x → Reached D x

def Uniform (k : ℕ) (F : Family) : Prop := ∀ x ∈ F, x.card = k

def Contains (F : Family) (x : Block) : Prop := ∃ y ∈ F, y ⊆ x

def Inside (F : Family) (x : Block) : Prop := ∃ y ∈ F, x ⊆ y

def row (H : Hubs) (F : Family) : Selection := F.image (H, ·)

def assemble (Q A B G : Family) : Selection :=
  row ∅ Q ∪ row {false} A ∪ row {true} B ∪ row univ G

def slice (D : Selection) (H : Hubs) : Family :=
  (D.filter fun x => x.1 = H).image Prod.snd

theorem mem_row {H J : Hubs} {F : Family} {x : Block} :
    (H, x) ∈ row J F ↔ J = H ∧ x ∈ F := by
  simp [row, and_comm]

theorem mem_assemble {H : Hubs} {x : Block} {Q A B G : Family} :
    (H, x) ∈ assemble Q A B G ↔
      ((∅ = H ∧ x ∈ Q) ∨ ({false} = H ∧ x ∈ A)) ∨
        ({true} = H ∧ x ∈ B) ∨ (univ = H ∧ x ∈ G) := by
  simp only [assemble, mem_union, mem_row, or_assoc]

theorem mem_slice {H : Hubs} {x : Block} {D : Selection} :
    x ∈ slice D H ↔ (H, x) ∈ D := by
  simp [slice]

theorem hubs_cases : ∀ H : Hubs, H = ∅ ∨ H = {false} ∨ H = {true} ∨ H = univ := by
  decide

theorem reassemble (D : Selection) :
    assemble (slice D ∅) (slice D {false}) (slice D {true}) (slice D univ) = D := by
  ext ⟨H, x⟩
  rw [mem_assemble]
  simp only [mem_slice]
  constructor
  · rintro ((⟨rfl, hx⟩ | ⟨rfl, hx⟩) | ⟨rfl, hx⟩ | ⟨rfl, hx⟩) <;> exact hx
  · intro hx
    rcases hubs_cases H with rfl | rfl | rfl | rfl
    · exact .inl (.inl ⟨rfl, hx⟩)
    · exact .inl (.inr ⟨rfl, hx⟩)
    · exact .inr (.inl ⟨rfl, hx⟩)
    · exact .inr (.inr ⟨rfl, hx⟩)

private theorem card_row (H : Hubs) (F : Family) : (row H F).card = F.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

private theorem rows_disjoint {H J : Hubs} (h : H ≠ J) (F K : Family) :
    Disjoint (row H F) (row J K) := by
  rw [disjoint_left]
  rintro ⟨I, x⟩ hx hy
  exact h ((mem_row.mp hx).1.trans (mem_row.mp hy).1.symm)

theorem card_assemble (Q A B G : Family) :
    (assemble Q A B G).card = Q.card + A.card + B.card + G.card := by
  have h₁ : Disjoint (row ∅ Q) (row {false} A) := rows_disjoint (by decide) _ _
  have h₂ : Disjoint (row ∅ Q ∪ row {false} A) (row {true} B) := by
    rw [disjoint_union_left]
    exact ⟨rows_disjoint (by decide) _ _, rows_disjoint (by decide) _ _⟩
  have h₃ : Disjoint (row ∅ Q ∪ row {false} A ∪ row {true} B) (row univ G) := by
    rw [disjoint_union_left, disjoint_union_left]
    exact ⟨⟨rows_disjoint (by decide) _ _, rows_disjoint (by decide) _ _⟩,
      rows_disjoint (by decide) _ _⟩
  rw [assemble, card_union_of_disjoint h₃, card_union_of_disjoint h₂, card_union_of_disjoint h₁]
  simp only [card_row]

theorem step_iff {x y : Block} (h : x.card + 1 = y.card) :
    (x ∆ y).card = 1 ↔ x ⊆ y := by
  constructor
  · intro hxy
    have h₁ := card_le_card (symmDiff_subset_sdiff' (s := x) (t := y))
    have h₂ := card_sdiff_add_card_inter x y
    have h₃ := card_sdiff_add_card_inter y x
    rw [inter_comm y x] at h₃
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  · intro hxy
    rw [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr hxy, empty_union,
      card_sdiff_of_subset hxy]
    omega

private theorem hub_step : ∀ H J : Hubs, (H ∆ J).card = 1 ↔
    (H.card = 1 ∧ J.card ≠ 1) ∨ (H.card ≠ 1 ∧ J.card = 1) := by
  decide

private def Near (F : Family) (x : Block) : Prop := ∃ y ∈ F, (x ∆ y).card = 1

private theorem near_lower {F : Family} {x : Block} {n : ℕ} (hf : Uniform n F)
    (hx : x.card = n + 1) : Near F x ↔ Contains F x := by
  unfold Near Contains
  refine exists_congr fun y => and_congr_right fun hy => ?_
  rw [symmDiff_comm]
  exact step_iff (by rw [hf y hy, hx])

private theorem near_upper {F : Family} {x : Block} {n : ℕ} (hf : Uniform (n + 1) F)
    (hx : x.card = n) : Near F x ↔ Inside F x := by
  unfold Near Inside
  refine exists_congr fun y => and_congr_right fun hy => ?_
  exact step_iff (by rw [hf y hy, hx])

private theorem adj_row {H J : Hubs} {F : Family} {x : Block} :
    (∃ y ∈ row J F, Adj (H, x) y) ↔
      ((H.card = 1 ∧ J.card ≠ 1) ∨ (H.card ≠ 1 ∧ J.card = 1)) ∧ Near F x := by
  rw [row, exists_mem_image]
  simp only [Adj, hub_step, Near]
  constructor
  · rintro ⟨y, hy, h, hd⟩
    exact ⟨h, y, hy, hd⟩
  · rintro ⟨h, y, hy, hd⟩
    exact ⟨y, hy, h, hd⟩

private theorem adj_union {D E : Selection} {z : Position} :
    (∃ y ∈ D ∪ E, Adj z y) ↔ (∃ y ∈ D, Adj z y) ∨ (∃ y ∈ E, Adj z y) := by
  simp only [mem_union, or_and_right, exists_or]

private theorem reached_rows {Q A B G : Family} {H : Hubs} {x : Block} :
    Reached (assemble Q A B G) (H, x) ↔
      (H = ∅ ∧ x ∈ Q) ∨ (H = {false} ∧ x ∈ A) ∨ (H = {true} ∧ x ∈ B) ∨
      (H = univ ∧ x ∈ G) ∨ (H.card = 1 ∧ (Near Q x ∨ Near G x)) ∨
      (H.card ≠ 1 ∧ (Near A x ∨ Near B x)) := by
  rw [Reached, mem_assemble]
  simp only [assemble, adj_union, adj_row, card_univ, Fintype.card_bool, card_empty, card_singleton]
  simp [and_or_left, or_assoc, or_left_comm, or_comm, eq_comm]

def Legal (Q A B G : Family) : Prop :=
  Uniform 4 Q ∧ Uniform 3 A ∧ Uniform 3 B ∧ Uniform 2 G

def Covers (Q A B G : Family) : Prop :=
  (∀ x : Block, x.card = 4 → x ∈ Q ∨ Contains (A ∪ B) x) ∧
  (∀ x : Block, x.card = 3 → (x ∈ A ∧ x ∈ B) ∨ Inside Q x ∨ Contains G x) ∧
  (∀ x : Block, x.card = 2 → x ∈ G ∨ Inside (A ∪ B) x)


theorem legal_iff {Q A B G : Family} :
    Legal Q A B G ↔ ∀ x ∈ assemble Q A B G, Vertex x := by
  constructor
  · rintro ⟨hq, ha, hb, hg⟩ ⟨H, x⟩ h
    rcases mem_assemble.mp h with ((⟨rfl, hx⟩ | ⟨rfl, hx⟩) | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · simp [Vertex, hq x hx]
    · simp [Vertex, ha x hx]
    · simp [Vertex, hb x hx]
    · change (univ : Hubs).card + x.card = 4
      rw [card_univ, Fintype.card_bool, hg x hx]
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx
    · simpa [Vertex] using h (∅, x) (mem_assemble.mpr (.inl (.inl ⟨rfl, hx⟩)))
    · have k := h ({false}, x) (mem_assemble.mpr (.inl (.inr ⟨rfl, hx⟩)))
      simp only [Vertex, card_singleton] at k
      omega
    · have k := h ({true}, x) (mem_assemble.mpr (.inr (.inl ⟨rfl, hx⟩)))
      simp only [Vertex, card_singleton] at k
      omega
    · have k := h (univ, x) (mem_assemble.mpr (.inr (.inr ⟨rfl, hx⟩)))
      simp only [Vertex, card_univ, Fintype.card_bool] at k
      omega

theorem contains_union {A B : Family} {x : Block} :
    Contains (A ∪ B) x ↔ Contains A x ∨ Contains B x := by
  simp only [Contains, mem_union, or_and_right, exists_or]

theorem inside_union {A B : Family} {x : Block} :
    Inside (A ∪ B) x ↔ Inside A x ∨ Inside B x := by
  simp only [Inside, mem_union, or_and_right, exists_or]

/-- The middle layer has two copies. They have the same open neighbourhood, so
    an unhit triple must occur in both copies of the selection. -/
theorem dominates_iff {Q A B G : Family} :
    Dominates (assemble Q A B G) ↔ Legal Q A B G ∧ Covers Q A B G := by
  rw [Dominates, ← legal_iff]
  refine and_congr_right fun h => ?_
  obtain ⟨hq, ha, hb, hg⟩ := h
  have q (x : Block) (hx : x.card = 4) : Reached (assemble Q A B G) (∅, x) ↔
      x ∈ Q ∨ Contains (A ∪ B) x := by
    rw [reached_rows, contains_union]
    simp [show (∅ : Hubs) ≠ {true, false} by decide,
      near_lower ha hx, near_lower hb hx]
  have a (x : Block) (hx : x.card = 3) : Reached (assemble Q A B G) ({false}, x) ↔
      x ∈ A ∨ Inside Q x ∨ Contains G x := by
    rw [reached_rows]
    simp [show ({false} : Hubs) ≠ {true, false} by decide,
      near_upper (n := 3) hq hx, near_lower hg hx]
  have b (x : Block) (hx : x.card = 3) : Reached (assemble Q A B G) ({true}, x) ↔
      x ∈ B ∨ Inside Q x ∨ Contains G x := by
    rw [reached_rows]
    simp [show ({true} : Hubs) ≠ {true, false} by decide,
      near_upper (n := 3) hq hx, near_lower hg hx]
  have g (x : Block) (hx : x.card = 2) : Reached (assemble Q A B G) (univ, x) ↔
      x ∈ G ∨ Inside (A ∪ B) x := by
    rw [reached_rows, inside_union, card_univ, Fintype.card_bool]
    simp [show ({true, false} : Hubs) ≠ {true} by decide,
      near_upper (n := 2) ha hx, near_upper (n := 2) hb hx]
  constructor
  · intro h
    refine ⟨fun x hx => (q x hx).mp (h _ (by simp [Vertex, hx])), ?_, ?_⟩
    · intro x hx
      rw [and_or_right]
      exact ⟨(a x hx).mp (h _ (by simp [Vertex, hx])), (b x hx).mp (h _ (by simp [Vertex, hx]))⟩
    · intro x hx
      apply (g x hx).mp
      exact h _ (by simp only [Vertex, card_univ, Fintype.card_bool, hx])
  · rintro ⟨h₁, h₂, h₃⟩ ⟨H, x⟩ hx
    change H.card + x.card = 4 at hx
    rcases hubs_cases H with rfl | rfl | rfl | rfl
    · rw [card_empty, zero_add] at hx
      exact (q x hx).mpr (h₁ x hx)
    · rw [card_singleton] at hx
      have ht : x.card = 3 := by omega
      exact (a x ht).mpr ((and_or_right.mp (h₂ x ht)).1)
    · rw [card_singleton] at hx
      have ht : x.card = 3 := by omega
      exact (b x ht).mpr ((and_or_right.mp (h₂ x ht)).2)
    · rw [card_univ, Fintype.card_bool] at hx
      have hp : x.card = 2 := by omega
      exact (g x hp).mpr (h₃ x hp)

/-- An exact parameterization for arbitrary selections of the actual graph. -/
theorem decompose {D : Selection} (h : Dominates D) :
    ∃ Q A B G : Family, D = assemble Q A B G ∧
      D.card = Q.card + A.card + B.card + G.card ∧ Legal Q A B G ∧ Covers Q A B G := by
  refine ⟨_, _, _, _, (reassemble D).symm, ?_, ?_⟩
  · exact (congrArg Finset.card (reassemble D)).symm.trans (card_assemble _ _ _ _)
  · exact dominates_iff.mp (by rw [reassemble]; exact h)

end NineToken

#print axioms NineToken.card_assemble
#print axioms NineToken.step_iff
#print axioms NineToken.dominates_iff
#print axioms NineToken.decompose
