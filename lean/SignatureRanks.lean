import SignatureModel

namespace LifeSignature

open Finset

private theorem rank_lt_six (x : Life) (i : Idx) : rankOf x i < 6 := by
  have h : (univ.filter fun j => x j < x i) ⊂ (univ : Finset Idx) := by
    refine ⟨filter_subset _ _, fun hsub => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (hsub (mem_univ i))).2
  simpa [rankOf, Idx] using card_lt_card h

private theorem rank_lt {x : Life} {i j : Idx} (h : x i < x j) :
    rankOf x i < rankOf x j := by
  apply card_lt_card
  constructor
  · intro l hl
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hl).2 h⟩
  · intro hsub
    exact lt_irrefl _ (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ i, h⟩))).2

private theorem rank_injective {x : Life} (hx : Function.Injective x) :
    Function.Injective (rankOf x) := by
  intro i j hij
  rcases lt_trichotomy (x i) (x j) with h | h | h
  · exact ((rank_lt h).ne hij).elim
  · exact hx h
  · exact ((rank_lt h).ne hij.symm).elim

theorem remaining_size {x : Life} (hx : Function.Injective x) {k : ℕ} (hk : k ≤ 6) :
    size (remaining x k) = 6 - k := by
  let r : Idx → Idx := fun i => ⟨rankOf x i, rank_lt_six x i⟩
  have hr : Function.Injective r := fun _ _ h => rank_injective hx (congrArg Fin.val h)
  have early : (univ.filter fun i => rankOf x i < k).card = k := by
    refine Eq.trans ?_ (card_range k)
    refine card_bij (fun i _ => rankOf x i) ?_ (fun _ _ _ _ h => rank_injective hx h) ?_
    · exact fun _ hi => mem_range.mpr (mem_filter.mp hi).2
    · intro b hb
      have hb' := mem_range.mp hb
      obtain ⟨i, hi⟩ := hr.bijective_of_finite.2 ⟨b, lt_of_lt_of_le hb' hk⟩
      have he : rankOf x i = b := congrArg Fin.val hi
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hb'⟩, he⟩
  have total := card_filter_add_card_filter_not (s := univ) (fun i => rankOf x i < k)
  rw [early] at total
  simpa [size, remaining, Idx] using congrArg (fun n => n - k) total

theorem remaining_comp (x : Life) (k : ℕ) (e : Equiv.Perm Idx) :
    remaining (x ∘ e) k = remaining x k ∘ e := by
  funext i
  have hr : rankOf (x ∘ e) i = rankOf x (e i) := by
    apply card_equiv e
    intro j
    simp
  simp [remaining, hr]

theorem mask_perm {m n : Mask} (h : size m = size n) :
    ∃ e : Equiv.Perm Idx, m ∘ e = n := by
  have ht : Fintype.card {i // n i = true} = Fintype.card {i // m i = true} := by
    simpa only [Fintype.card_subtype, size] using h.symm
  have hc : ∀ b : Bool, Fintype.card {i // n i = b} = Fintype.card {i // m i = b} := by
    intro b
    cases b
    · simpa only [Fintype.card_subtype, Bool.not_eq_true] using
        Fintype.card_compl_eq_card_compl (fun i => n i = true) (fun i => m i = true) ht
    · exact ht
  let fibers : ∀ b, {i // n i = b} ≃ {i // m i = b} := fun b => Fintype.equivOfCardEq (hc b)
  exact ⟨Equiv.ofFiberEquiv fibers, funext (Equiv.ofFiberEquiv_map fibers)⟩

end LifeSignature
