import SlowDefs

/-! The slow coloring cost equals the minimum positive color sum under raising. -/
namespace Slow
open Finset

private theorem chromatic_le {V : Type*} (G : SimpleGraph V) (S : Finset V) (f : V → ℕ)
    (hf : Coloring G S f) : chromatic G S ≤ ∑ x ∈ S, f x :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- The minimum positive color sum is attained. -/
theorem optimal {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ f : V → ℕ, Coloring G S f ∧ (∑ x ∈ S, f x) = chromatic G S := by
  have hne : {n | ∃ f : V → ℕ, Coloring G S f ∧ (∑ x ∈ S, f x) = n}.Nonempty := by
    refine ⟨_, fun x => (Fintype.equivFin V x).val + 1, ⟨?_, ?_⟩, rfl⟩
    · intro x _ y _ hxy h
      have h' : (Fintype.equivFin V x).val = (Fintype.equivFin V y).val := Nat.succ.inj h
      exact hxy.ne ((Fintype.equivFin V).injective (Fin.ext h'))
    · intro x _
      exact Nat.succ_pos _
  exact Nat.sInf_mem hne

private theorem sdiff_lt {V : Type*} [DecidableEq V] {S I : Finset V}
    (hI : I ⊆ S) (hn : I.Nonempty) : (S \ I).card < S.card := by
  have h := card_sdiff_add_card_eq_card hI
  have := hn.card_pos
  omega

/-- Every feasible budget is at least the minimum color sum. -/
theorem budget_lower {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (b : ℕ) (hb : Budget G S b) : chromatic G S ≤ b := by
  induction hn : S.card using Nat.strong_induction_on generalizing S b with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have h := chromatic_le G ∅ (fun _ => 1) ⟨by simp [Proper], by simp⟩
      simp only [sum_empty] at h
      omega
    · rw [Budget] at hb
      obtain ⟨I, c, hI, hIn, hfree, hc, hrec⟩ := hb S (Subset.refl S) hS
      have hlt := sdiff_lt hI hIn
      have hle := ih _ hlt (S \ I) c (hrec hlt) rfl
      obtain ⟨g, ⟨hg, hpos⟩, hsum⟩ := optimal G (S \ I)
      have hcol : Coloring G S (fun x => (if x ∈ I then 0 else g x) + 1) := by
        refine ⟨?_, fun x _ => Nat.succ_pos _⟩
        intro x hx y hy hxy h
        have h' : (if x ∈ I then 0 else g x) = (if y ∈ I then 0 else g y) := Nat.succ.inj h
        by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I
        · exact hfree x hxI y hyI hxy
        · have := hpos y (mem_sdiff.2 ⟨hy, hyI⟩)
          simp only [hxI, hyI, ite_true, ite_false] at h'
          omega
        · have := hpos x (mem_sdiff.2 ⟨hx, hxI⟩)
          simp only [hxI, hyI, ite_true, ite_false] at h'
          omega
        · simp only [hxI, hyI, ite_false] at h'
          exact hg x (mem_sdiff.2 ⟨hx, hxI⟩) y (mem_sdiff.2 ⟨hy, hyI⟩) hxy h'
      have h1 := chromatic_le G S _ hcol
      have h2 : (∑ x ∈ S, (if x ∈ I then 0 else g x)) = ∑ x ∈ S \ I, g x := by
        rw [← sum_sdiff hI, sum_eq_zero (s := I) (fun x hx => ite_eq_left hx), add_zero]
        exact sum_congr rfl fun x hx => ite_eq_right (mem_sdiff.1 hx).2
      rw [sum_add_distrib, h2, hsum, ← card_eq_sum_ones] at h1
      omega

private theorem budget_upper {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (he : ∀ (S N : Finset V), N ⊆ S → ∀ f : V → ℕ, Proper G S f →
      ∃ g : V → ℕ, Proper G S g ∧ (∀ x ∈ N, 0 < g x) ∧
        (∑ x ∈ S, g x) ≤ (∑ x ∈ S, f x) + N.card)
    (S : Finset V) : Budget G S (chromatic G S) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rw [Budget]
    intro M hM hMn
    obtain ⟨f, ⟨hf, hpos⟩, hsum⟩ := optimal G S
    have hdec : Proper G S (fun x => f x - 1) := by
      intro x hx y hy hxy h
      have h1 := hpos x hx
      have h2 := hpos y hy
      have h3 : f x - 1 = f y - 1 := h
      exact hf x hx y hy hxy (by omega)
    have hs : (∑ x ∈ S, (f x - 1)) + S.card = chromatic G S := by
      rw [← hsum, card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun x hx => Nat.sub_add_cancel (hpos x hx)
    obtain ⟨g, hg, hgN, hgs⟩ := he S (S \ M) sdiff_subset _ hdec
    have hcard := card_sdiff_add_card_eq_card hM
    have hMp := hMn.card_pos
    have hbound : M.card + ∑ x ∈ S, g x ≤ chromatic G S := by omega
    have hIS : S.filter (fun x => g x = 0) ⊆ S := filter_subset _ _
    have hIM : S.filter (fun x => g x = 0) ⊆ M := by
      intro x hx
      obtain ⟨hxS, hx0⟩ := mem_filter.1 hx
      by_contra hxM
      have := hgN x (mem_sdiff.2 ⟨hxS, hxM⟩)
      omega
    have hIn : (S.filter (fun x => g x = 0)).Nonempty := by
      by_contra hem
      have hcol : Coloring G S g := by
        refine ⟨hg, fun x hx => Nat.pos_of_ne_zero fun h0 => ?_⟩
        exact hem ⟨x, mem_filter.2 ⟨hx, h0⟩⟩
      have := chromatic_le G S g hcol
      omega
    have hlt := sdiff_lt hIS hIn
    refine ⟨S.filter (fun x => g x = 0), chromatic G (S \ S.filter (fun x => g x = 0)),
      hIM, hIn, ?_, ?_, fun _ => ih _ hlt _ rfl⟩
    · intro x hx y hy hxy
      obtain ⟨hxS, hx0⟩ := mem_filter.1 hx
      obtain ⟨hyS, hy0⟩ := mem_filter.1 hy
      exact hg x hxS y hyS hxy (hx0.trans hy0.symm)
    · have hcol : Coloring G (S \ S.filter (fun x => g x = 0)) g := by
        refine ⟨fun x hx y hy => hg x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1, ?_⟩
        intro x hx
        obtain ⟨hxS, hxI⟩ := mem_sdiff.1 hx
        exact Nat.pos_of_ne_zero fun h0 => hxI (mem_filter.2 ⟨hxS, h0⟩)
      have h1 := chromatic_le G _ g hcol
      have h2 : (∑ x ∈ S \ S.filter (fun x => g x = 0), g x) ≤ ∑ x ∈ S, g x :=
        (Nat.le_add_right _ _).trans_eq (sum_sdiff hIS)
      omega

/-- If proper maps can be raised at unit cost per vertex, cost is the minimum color sum. -/
theorem equality {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (he : ∀ (S N : Finset V), N ⊆ S → ∀ f : V → ℕ, Proper G S f →
      ∃ g : V → ℕ, Proper G S g ∧ (∀ x ∈ N, 0 < g x) ∧
        (∑ x ∈ S, g x) ≤ (∑ x ∈ S, f x) + N.card)
    (S : Finset V) :
    cost G S = chromatic G S ∧ Budget G S (chromatic G S) := by
  have hu := budget_upper G he S
  have hne : {b | Budget G S b}.Nonempty := ⟨_, hu⟩
  exact ⟨le_antisymm (Nat.sInf_le hu) (budget_lower G S _ (Nat.sInf_mem hne)), hu⟩

end Slow

#print axioms Slow.optimal
#print axioms Slow.budget_lower
#print axioms Slow.equality
