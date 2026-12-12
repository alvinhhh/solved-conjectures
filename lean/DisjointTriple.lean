import DisjointGreedy
import DisjointCollision

/-! A repeated forbidden shift removes the equality case for triples. -/
namespace DisjointFactors
open Finset
variable {G : Type*} [Group G]

private theorem first_unique {A B C : Finset G} (hu : UniqueProducts [A,B,C])
    {a b c a' b' c' : G} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (hc' : c' ∈ C)
    (he : a*b*c = a'*b'*c') : a = a' := by
  have h : [a,b,c] = [a',b',c'] := (hu (a*b*c)).unique
    ⟨.cons ha (.cons hb (.cons hc .nil)), by simp [mul_assoc]⟩
    ⟨.cons ha' (.cons hb' (.cons hc' .nil)), by simpa [mul_assoc] using he.symm⟩
  exact (List.cons.inj h).1

private theorem disjoint_last {A B C : Finset G} (hu : UniqueProducts [A,B,C])
    {a a' b c : G} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a')
    (hb : b ∈ B) (hc : c ∈ C) (d : G) (hd : a*d = a'*b*c) :
    ∀ y ∈ B, ∀ z ∈ C, d⁻¹*y*c ≠ c⁻¹*z := by
  intro y hy z hz he
  apply hne
  apply first_unique hu ha hy hc ha' hb hz
  calc
    a*y*c = (a*d)*(d⁻¹*y*c) := by simp [mul_assoc]
    _ = a'*b*z := by rw [he, hd]; simp [mul_assoc]

theorem triple [Fintype G] (A B C : Finset G)
    (ha : 1 < A.card) (hb : 1 < B.card) (hc : 1 < C.card)
    (hcard : A.card * (B.card * C.card) = Fintype.card G)
    (hu : UniqueProducts [A,B,C]) :
    ∃ (T : List (Finset G)) (g v : G), T.Pairwise Disjoint ∧ Shifted g [A,B,C] T v := by
  classical
  obtain ⟨a, ha, a', ha', hne⟩ := one_lt_card.mp ha
  obtain ⟨b, hB⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨c, hC⟩ := card_pos.mp (show 0 < C.card by omega)
  let d := a⁻¹*(a'*b*c)
  have hd : a*d = a'*b*c := mul_inv_cancel_left _ _
  let D := B.image (fun y => d⁻¹*y*c)
  let E := C.image (fun z => c⁻¹*z)
  have hD : D.card = B.card := card_image_of_injective _
    (fun _ _ he => mul_left_cancel (mul_right_cancel he))
  have hE : E.card = C.card := card_image_of_injective _ (fun _ _ he => mul_left_cancel he)
  have hde : Disjoint D E := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, he⟩ := mem_image.mp hy
    exact disjoint_last hu ha ha' hne hB hC d hd y hy' z hz he.symm
  have hnum : A.card * (D ∪ E).card ≤ Fintype.card G := by
    rw [← hcard]
    apply Nat.mul_le_mul_left
    apply le_trans (card_union_le D E)
    rw [hD, hE]
    have h₁ := Nat.mul_le_mul_right C.card (show 2 ≤ B.card from hb)
    have h₂ := Nat.mul_le_mul_left B.card (show 2 ≤ C.card from hc)
    omega
  have h₁ : (a'*d)⁻¹*a*d ∈ D ∪ E := by
    apply mem_union_left
    apply mem_image.mpr
    refine ⟨b, hB, ?_⟩
    rw [mul_assoc _ a d, hd]
    simp [mul_assoc]
  have h₂ : (a'*d)⁻¹*a'*d ∈ D ∪ E := by
    apply mem_union_right
    exact mem_image.mpr ⟨c, hC, by simp [mul_assoc]⟩
  obtain ⟨g, F, hf, hdis, hm⟩ := collision A (D ∪ E) d hnum a a' ha ha' hne _ h₁ h₂
  have hfd := hdis.mono_right (show D ≤ D ∪ E from subset_union_left)
  have hfe := hdis.mono_right (show E ≤ D ∪ E from subset_union_right)
  refine ⟨[F,D,E], g, 1⁻¹, by simp [List.pairwise_cons, hfd, hfe, hde], ?_⟩
  apply Shifted.cons (r := d) hf hm
  apply Shifted.cons (r := c) hD (fun _ hy => mem_image_of_mem _ hy)
  apply Shifted.cons (r := 1) hE
  · intro z hz
    rw [mul_one]
    exact mem_image_of_mem _ hz
  · simpa using (Shifted.nil (1 : G))

end DisjointFactors
