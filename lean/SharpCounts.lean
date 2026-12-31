import SharpRecovery
import SharpProjection

/-! Exact normalized counts for a period projection, including the case
of an empty family of complements. -/

namespace SharpSeries

open scoped Classical

variable {G : Type} [AddCommGroup G] {K L : AddSubgroup G} {A D : Set G}

def liftAll (kl : K ≤ L) (p : L ≤ phase K A)
    (w : Σ d : codes L A, Paint K L d.val) : codes K A :=
  ⟨selected w.2,(selected_choice w.2 w.1.property kl).lift w.1.property kl p⟩

theorem lift_bijective (kl : K ≤ L) (p : L ≤ phase K A) :
    Function.Bijective (liftAll kl p) := by
  constructor
  · rintro ⟨d,f⟩ ⟨c,g⟩ e
    have eq : selected f = selected g := congrArg Subtype.val e
    have he : d = c := by
      apply Subtype.ext
      rw [← (selected_choice f d.property kl).image,
          ← (selected_choice g c.property kl).image,eq]
    subst c
    have same := selected_injective d.property eq
    rw [same]
  · rintro ⟨B,hB⟩
    change Cover K A B at hB
    have proj := hB.project kl p
    obtain ⟨f,he⟩ := (hB.section p).paint proj kl
    exact ⟨⟨⟨_,proj⟩,f⟩,Subtype.ext he⟩

noncomputable def factor (K L : AddSubgroup G) (A : Set G) :=
  Nat.card (Palette K L) ^ (size L A - 1)

variable [Finite G]

theorem slot_card (h : Cover L A D) : Nat.card (Slot L D) = size L A - 1 := by
  have hz : (0 : G ⧸ L) ∈ labels L D := ⟨0,h.zero,map_zero _⟩
  have one : Nat.card {x : labels L D // x.val = 0} = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨⟨0,hz⟩,rfl⟩,fun x => ?_⟩
    exact Subtype.ext (Subtype.ext x.property)
  let := Fintype.ofFinite (labels L D)
  rw [← h.size,← one]
  unfold Slot
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_compl (fun z : labels L D => z.val = 0)

theorem paint_card (K : AddSubgroup G) (h : Cover L A D) :
    Nat.card (Paint K L D) = factor K L A := by
  rw [Paint,Nat.card_fun,slot_card h,factor]

theorem factor_pos (K L : AddSubgroup G) (A : Set G) : 0 < factor K L A :=
  Nat.pow_pos Nat.card_pos

theorem period_count (kl : K ≤ L) (p : L ≤ phase K A) :
    count K A = factor K L A * count L A := by
  let := Fintype.ofFinite (codes L A)
  have e := Nat.card_eq_of_bijective _ (lift_bijective kl p)
  rw [count,count,← e,Nat.card_sigma]
  have same (d : codes L A) : Nat.card (Paint K L d.val) = factor K L A :=
    paint_card K d.property
  simp only [same,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card,
    Nat.mul_comm]


end SharpSeries
