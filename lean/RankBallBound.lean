import RankDimension
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.GroupWithZero.Units.Fintype

noncomputable section
open Classical

namespace RankKernel

variable {F J : Type*} [Field F] [Fintype J]
  {C : Set (J → F)}

private def ballWord (x : J → F) (s : Finset J) :
    Option (↥sᶜ × Fˣ) → J → F
  | none => x
  | some (i, a) => Function.update x i.val (x i.val + (a : F))

private theorem ballWord_off (x : J → F) (s : Finset J)
    (i : ↥sᶜ) (a : Fˣ) {j : J} (hji : j ≠ i.val) :
    ballWord x s (some (i, a)) j = x j := by
  exact Function.update_of_ne hji _ _

private theorem ballWord_close (x : J → F) (s : Finset J)
    (e : Option (↥sᶜ × Fˣ)) :
    ∀ i j, ballWord x s e i ≠ x i → ballWord x s e j ≠ x j → i = j := by
  rcases e with _ | ⟨k, a⟩
  · exact fun _ _ h => absurd rfl h
  · intro i j hi hj
    have hik : i = k.val := by_contra fun h => hi (ballWord_off x s k a h)
    have hjk : j = k.val := by_contra fun h => hj (ballWord_off x s k a h)
    exact hik.trans hjk.symm

private theorem ballWord_injective (x : J → F) (s : Finset J) :
    Function.Injective (ballWord x s) := by
  have changed (i : ↥sᶜ) (a : Fˣ) :
      ballWord x s (some (i, a)) i.val ≠ x i.val := by
    simp [ballWord]
  rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) h
  · rfl
  · exact (changed j b (congrFun h.symm j.val)).elim
  · exact (changed i a (congrFun h i.val)).elim
  · have hij : i = j := by
      apply Subtype.ext
      by_contra hne
      exact changed i a ((congrFun h i.val).trans (ballWord_off x s j b hne))
    subst j
    have hab : a = b := by
      apply Units.ext
      apply add_left_cancel (a := x i.val)
      simpa [ballWord] using congrFun h i.val
    rw [hab]

variable [Fintype F]

/-- Puncturing coordinates that vanish on a linear subcode preserves disjoint
radius-one balls, giving the sphere-packing bound in the remaining coordinates. -/
theorem submodule_punctured_ball_bound (hp : Perfect C)
    (K : Submodule F (J → F)) (hKC : (K : Set (J → F)) ⊆ C)
    (s : Finset J) (hs : ∀ h : K, ∀ i ∈ s, h.val i = 0) :
    Fintype.card F ^ Module.finrank F K *
      (1 + (Fintype.card J - s.card) * (Fintype.card F - 1)) ≤
        Fintype.card F ^ (Fintype.card J - s.card) := by
  let encode : K × Option (↥sᶜ × Fˣ) → (↥sᶜ → F) :=
    fun p i => ballWord p.1.val s p.2 i.val
  have hz (h : K) (e : Option (↥sᶜ × Fˣ)) (i : J) (hi : i ∈ s) :
      ballWord h.val s e i = 0 := by
    rcases e with _ | ⟨j, a⟩
    · exact hs h i hi
    · rw [ballWord_off]
      · exact hs h i hi
      · intro hij
        exact (Finset.mem_compl.mp j.property) (hij ▸ hi)
  have he : Function.Injective encode := by
    rintro ⟨h, e⟩ ⟨k, g⟩ heq
    have hw : ballWord h.val s e = ballWord k.val s g := by
      funext i
      by_cases hi : i ∈ s
      · rw [hz h e i hi, hz k g i hi]
      · exact congrFun heq ⟨i, Finset.mem_compl.mpr hi⟩
    have hhk : h = k := by
      apply Subtype.ext
      apply (hp (ballWord h.val s e)).unique
      · exact ⟨hKC h.property, ballWord_close h.val s e⟩
      · rw [hw]
        exact ⟨hKC k.property, ballWord_close k.val s g⟩
    subst k
    exact Prod.ext rfl (ballWord_injective h.val s hw)
  have hb := Fintype.card_le_of_injective encode he
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_units,
    Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
    Module.card_eq_pow_finrank (K := F) (V := K), Nat.add_comm] using hb

omit [Fintype F] [Fintype J] in
/-- The translation kernel lies in every code containing zero. -/
theorem translationKernel_subset (h0 : (0 : J → F) ∈ C) :
    (translationKernel C : Set (J → F)) ⊆ C := by
  intro h hh
  simpa using hh 0 h0 1

/-- A reusable sphere-packing bound for any set of coordinates zero on the kernel. -/
theorem kernel_punctured_ball_bound (hp : Perfect C) (h0 : (0 : J → F) ∈ C)
    (s : Finset J) (hs : ∀ h : translationKernel C, ∀ i ∈ s, h.val i = 0) :
    Fintype.card F ^ Module.finrank F (translationKernel C) *
      (1 + (Fintype.card J - s.card) * (Fintype.card F - 1)) ≤
        Fintype.card F ^ (Fintype.card J - s.card) :=
  submodule_punctured_ball_bound hp (translationKernel C) (translationKernel_subset h0) s hs

/-- A rank drop costs the kernel at least the redundancy plus `H` dimensions. -/
theorem drop_dimension_bound (hp : Perfect C) (hc : Conic C)
    (hr : affineSpan F C = ⊤) (d : ℕ)
    (h3 : 3 ≤ Fintype.card F ^ d)
    (hH : Fintype.card F * Fintype.card F ^ d =
      1 + Fintype.card J * (Fintype.card F - 1))
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    (hdrop : affineSpan F (relabel σ π '' C) ≠ ⊤) :
    Module.finrank F (translationKernel C) + d + Fintype.card F ^ d ≤
      Fintype.card J := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (drop_bound hp hc hr hH h3 σ π hdrop)
  obtain ⟨c, ⟨hc', _⟩, _⟩ := hp 0
  have h0 : (0 : J → F) ∈ C := by simpa using hc c hc' 0
  have hb := kernel_punctured_ball_bound hp h0 s (fun h i hi =>
    kernel_zero_on_fixedPositions i (hs hi) h)
  rw [hcard] at hb
  have hle := redundancy_le_length hH h3
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hvolume : 1 + (Fintype.card J - Fintype.card F ^ d) *
      (Fintype.card F - 1) = Fintype.card F ^ d := by
    have he : Fintype.card F * Fintype.card F ^ d =
        Fintype.card F ^ d * (Fintype.card F - 1) + Fintype.card F ^ d := by
      calc
        _ = ((Fintype.card F - 1) + 1) * Fintype.card F ^ d := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card F)]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Fintype.card F - 1)]
    have hn : Fintype.card J * (Fintype.card F - 1) =
        (Fintype.card J - Fintype.card F ^ d) * (Fintype.card F - 1) +
          Fintype.card F ^ d * (Fintype.card F - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    omega
  rw [hvolume, ← Nat.pow_add] at hb
  have hd := (Nat.pow_le_pow_iff_right hq).mp hb
  omega

end RankKernel
