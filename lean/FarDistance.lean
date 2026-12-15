import FarPrefix
import Mathlib.Tactic.Linarith

namespace FarBasis
open Finset
variable {α : Type*} [DecidableEq α]

def dist (B A : Finset α) := (B \ A).card

def edits (A B : Finset α) := (A \ B) ∪ (B \ A)

private theorem two_sides (A C X : Finset α) :
    (X ∩ edits A C).card = (X ∩ (A \ C)).card + (X ∩ (C \ A)).card := by
  rw [edits, inter_union_distrib_left, card_union_of_disjoint]
  rw [disjoint_left]
  intro x h g
  exact (mem_sdiff.mp (mem_inter.mp g).2).2 (mem_sdiff.mp (mem_inter.mp h).2).1

theorem distance_identity (A B C : Finset α) :
    dist B C + (edits A B ∩ edits A C).card = dist B A + dist A C := by
  have left : edits A B ∩ (A \ C) = (A \ C) ∩ (A \ B) := by
    ext; simp only [edits,mem_inter,mem_union,mem_sdiff]; tauto
  have right : edits A B ∩ (C \ A) = (B \ A) ∩ (C \ A) := by
    ext; simp only [edits,mem_inter,mem_union,mem_sdiff]; tauto
  have e : (A \ C) \ (A \ B) = (B \ C) ∩ A := by
    ext; simp only [mem_inter,mem_sdiff]; tauto
  have f : (B \ A) \ (C \ A) = (B \ C) \ A := by
    ext; simp only [mem_sdiff]; tauto
  have p := card_sdiff_add_card_inter (A \ C) (A \ B)
  have q := card_sdiff_add_card_inter (B \ A) (C \ A)
  have r := card_sdiff_add_card_inter (B \ C) A
  rw [e] at p
  rw [f] at q
  rw [two_sides,left,right]
  unfold dist
  omega

theorem split_hits {X F : Finset α} (A C : Finset α) (hf : F ⊆ X) :
    (X ∩ edits A C).card = (F ∩ edits A C).card +
      (X ∩ ((A \ C) \ F)).card + (X ∩ ((C \ A) \ F)).card := by
  have part (U : Finset α) : (X ∩ U).card = (F ∩ U).card + (X ∩ (U \ F)).card := by
    have he : (X ∩ U) \ (F ∩ U) = X ∩ (U \ F) := by
      ext; simp only [mem_sdiff,mem_inter]; tauto
    have eq := card_sdiff_add_card_eq_card (show F ∩ U ⊆ X ∩ U from inter_subset_inter_right hf)
    rw [he] at eq
    omega
  rw [two_sides,two_sides,part (A \ C),part (C \ A)]
  omega

theorem forced_bound {F A O : Finset α} (C : Finset α) (hF : F ⊆ edits A O)
    (ho : O.card = A.card) (good : dist O A ≤ dist O C) :
    (F ∩ edits A C).card ≤ min (dist A C) (2*dist O A) := by
  have sm := card_le_card (show F ∩ edits A C ⊆ edits A O ∩ edits A C from inter_subset_inter_right hF)
  have hi := card_le_card (show F ∩ edits A C ⊆ F from inter_subset_left)
  have hf := card_le_card hF
  have size : (edits A O).card ≤ 2*dist O A := by
    have he := (card_sdiff_eq_card_sdiff_iff (s:=O) (t:=A)).mpr ho
    have h := card_union_le (A \ O) (O \ A)
    unfold edits dist
    omega
  have eq := distance_identity A O C
  omega

def limit (b R d : ℕ) := max (2*R) d / (4*b) + 1

private theorem arithmetic {b R d y m p q z : ℕ} (hb : 0 < b)
    (hy : R ≤ y) (hm : m ≤ min d (2*R)) (hp : p < limit b R d)
    (hq : q < limit b R d) (eq : z+(m+p+q) = y+d) :
    b*R ≤ b*z+R := by
  have aux (w : ℕ) (hw : w < limit b R d) : 4*b*w ≤ max (2*R) d := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 4*b)).mp (Nat.lt_succ_iff.mp hw)
  have a := aux p hp
  have c := aux q hq
  rcases le_total d (2*R) with low | high
  · rw [max_eq_left low] at a c
    have bd : R ≤ z+p+q := by omega
    have t := Nat.mul_le_mul_left b bd
    nlinarith only [a,c,t]
  · rw [max_eq_right high] at a c
    have bd : R+d ≤ z+p+q+2*R := by omega
    have t := Nat.mul_le_mul_left b bd
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le high
    have u := Nat.mul_le_mul_right l hb
    nlinarith only [a,c,t,hl,u,congrArg (b*·) hl]

/-- Once the rounded candidate passes the anchor and the two separate
residual tests, its distance guarantee holds for every input basis. -/
theorem certified {b : ℕ} {A O B F : Finset α} (S : Finset (Finset α))
    (hb : 0 < b) (ho : O.card = A.card) (opt : ∀ C ∈ S, dist O A ≤ dist O C)
    (anchor : dist O A ≤ dist B A) (forced : F ⊆ edits A O)
    (kept : F ⊆ edits A B)
    (minus : ∀ C ∈ S,
      (edits A B ∩ ((A \ C) \ F)).card < limit b (dist O A) (dist A C))
    (plus : ∀ C ∈ S,
      (edits A B ∩ ((C \ A) \ F)).card < limit b (dist O A) (dist A C)) :
    ∀ C ∈ S, b * dist O A ≤ b * dist B C + dist O A := by
  intro C hc
  apply arithmetic hb anchor (forced_bound C forced ho (opt C hc)) (minus C hc) (plus C hc)
  rw [← split_hits A C kept]
  exact distance_identity A B C

end FarBasis

#print axioms FarBasis.dist
#print axioms FarBasis.edits
#print axioms FarBasis.distance_identity
#print axioms FarBasis.split_hits
#print axioms FarBasis.forced_bound
#print axioms FarBasis.limit
#print axioms FarBasis.certified
