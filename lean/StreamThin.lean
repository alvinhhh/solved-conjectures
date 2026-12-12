import StreamAnswer

/-! A lengthwise cardinality condition suffices. Every selector and the
language of singleton classes meet it with the same pattern-count bound. -/
noncomputable section
namespace BinomialRows.Stream
open Finset Weighted
open scoped Classical

variable {α : Type*} [LinearOrder α] [Fintype α] {k n γ : ℕ}

def sectionWords (L : List α → Prop) (n : ℕ) : Finset (List α) :=
  (univ.image (fun x : Fin n → α => List.ofFn x)).filter L

theorem section_mem {L : List α → Prop} {w : List α} :
    w ∈ sectionWords L n ↔ w.length = n ∧ L w := by
  unfold sectionWords
  rw [mem_filter]
  refine and_congr_left (fun _ => ?_)
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · rintro rfl
    exact mem_image.mpr ⟨w.get,mem_univ _,List.ofFn_get _⟩

def Thin (k n γ : ℕ) (L : List α → Prop) : Prop :=
  (∀ w : List α, w.length = n → UniqueClass k w → L w) ∧
  (sectionWords L n).card ≤ (2^γ)^(n.log2+1)

private theorem bits (n : ℕ) : n+1 ≤ 2^(n.log2+1) := by
  by_cases hn : n = 0
  · subst n; decide
  exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

theorem thin_of_card {L : List α → Prop}
    (hs : ∀ w : List α, w.length = n → UniqueClass k w → L w)
    (hg : (sectionWords L n).card ≤ (n+1)^γ) : Thin k n γ L := by
  refine ⟨hs,hg.trans ?_⟩
  rw [← Nat.pow_mul,Nat.mul_comm γ,Nat.pow_mul]
  exact Nat.pow_le_pow_left (bits n) _

theorem thin_of_representatives (hk : 1 ≤ k) (n : ℕ) (L : List α → Prop)
    (hs : ∀ w, UniqueClass k w → L w)
    (hrep : ∀ v w, L v → L w → Equivalent k v w → v = w) :
    Thin k n (profile_degree (Fintype.card α) k) L := by
  refine ⟨fun w _ => hs w,?_⟩
  have hm (a : ↥(sectionWords L n)) := section_mem.mp a.property
  choose f he hl using fun a : ↥(sectionWords L n) => least_equivalent hk a.val
  let g : ↥(sectionWords L n) → Slice α k n :=
    fun a => ⟨f a,(equiv_length hk (he a)).trans (hm a).1,hl a⟩
  have hi : Function.Injective g := by
    intro a b hab
    have ef : f a = f b := congrArg Subtype.val hab
    apply Subtype.ext
    apply hrep _ _ (hm a).2 (hm b).2
    intro t ht
    rw [← he a t ht,← he b t ht,ef]
  have hc := (Fintype.card_le_of_injective g hi).trans (class_upper α k n)
  rw [Fintype.card_coe] at hc
  exact hc.trans (capacity_bound _ _ _ _ (bits n))

theorem thin_singleton (hk : 1 ≤ k) (n : ℕ) :
    Thin k n (profile_degree (Fintype.card α) k) (UniqueClass (α:=α) k) :=
  thin_of_representatives hk n _ (fun _ h => h) (fun v _ _ hw => hw v)

theorem thin_selector (hk : 1 ≤ k) (n : ℕ) (L : List α → Prop)
    (h : ∀ w, ∃! v, L v ∧ Equivalent k v w) :
    Thin k n (profile_degree (Fintype.card α) k) L := by
  refine thin_of_representatives hk n L ?_ ?_
  · intro w hw
    obtain ⟨v,⟨hv,he⟩,_⟩ := h w
    exact hw v he ▸ hv
  · exact fun v w hv hw he => (h w).unique ⟨hv,he⟩ ⟨hw,fun _ _ => rfl⟩

end BinomialRows.Stream

#print axioms BinomialRows.Stream.sectionWords
#print axioms BinomialRows.Stream.section_mem
#print axioms BinomialRows.Stream.Thin
#print axioms BinomialRows.Stream.thin_of_card
#print axioms BinomialRows.Stream.thin_of_representatives
#print axioms BinomialRows.Stream.thin_singleton
#print axioms BinomialRows.Stream.thin_selector
