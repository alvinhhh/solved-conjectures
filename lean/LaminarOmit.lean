import LaminarModel

noncomputable section
namespace LaminarConsistency
open Finset
open scoped Classical

def cost (s : Bool) (c : Candidate) : ℕ := if c ∈ pair s then 2 else 1

theorem candidate_count : Fintype.card Candidate = 66 := by
  let e : Candidate ≃ (Bool × Fin 16) ⊕ (Bool × Bool) ⊕ Fin 19 ⊕ Fin 11 :=
    { toFun := fun
        | .block s u => .inl (s, u)
        | .pair s a => .inr (.inl (s, a))
        | .outer d => .inr (.inr (.inl d))
        | .small f => .inr (.inr (.inr f))
      invFun := fun
        | .inl (s, u) => .block s u
        | .inr (.inl (s, a)) => .pair s a
        | .inr (.inr (.inl d)) => .outer d
        | .inr (.inr (.inr f)) => .small f
      left_inv := by intro c; cases c <;> rfl
      right_inv := by rintro (⟨s, u⟩ | ⟨s, a⟩ | d | f) <;> rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod]

private def index (i : Fin 5) : Fin 19 := ⟨i.val, by omega⟩

/-- Only the core and its matching outer row can contribute. -/
private theorem core_support (s : Bool) (i : Fin 5) (c : Candidate)
    (hc : c ∈ approval (.core s)) :
    supp approval (mass (start s i)) c =
      294525 + if c ∈ approval (.outer s (index i)) then 294525 else 0 := by
  have hcore : mass (start s i) (.core s) = 294525 := by
    change ({i} ×ˢ range (if s = s then 294525 else 117810) : Finset Slot).card = _
    simp
  have houter : mass (start s i) (.outer s (index i)) = 294525 := by
    rw [mass, start, ite_eq_left rfl, ite_eq_left (show i.val = (index i).val from rfl)]
    change ((univ : Finset (Fin 5)) ×ˢ range 58905).card = _
    simp
  let rows : Finset Ballot := {.core s, .outer s (index i)}
  unfold supp
  rw [← sum_subset (subset_univ rows)]
  · simp [rows, hc, hcore, houter]
  intro b _ hb
  cases b with
  | linked | singleD => simp [mass, start]
  | core t =>
    have ht : s ≠ t := by
      intro e
      exact hb (by simp [rows, e])
    simp only [approval, mem_union, block, pair, mem_image, mem_univ, true_and] at hc
    rcases hc with (⟨u, rfl⟩ | ⟨a, rfl⟩) <;> simp [approval, block, pair, ht, Ne.symm ht]
  | outer t d =>
    by_cases ht : t = s
    · subst t
      have hd : i.val ≠ d.val := by
        intro e
        have he : index i = d := Fin.ext e
        exact hb (by simp [rows, he])
      simp [mass, start, hd]
    · simp only [approval, mem_union, block, pair, mem_image, mem_univ, true_and] at hc
      rcases hc with (⟨u, rfl⟩ | ⟨a, rfl⟩) <;> simp [approval, block, ht]
  | singleF =>
    simp only [approval, mem_union, block, pair, mem_image, mem_univ, true_and] at hc
    rcases hc with (⟨u, rfl⟩ | ⟨a, rfl⟩) <;> simp [approval]

theorem core_price (s : Bool) (i : Fin 5) (c : Candidate) (hc : c ∈ approval (.core s)) :
    supp approval (mass (start s i)) c * cost s c = 589050 := by
  rw [core_support s i c hc]
  simp only [approval, mem_union, block, pair, mem_image, mem_univ, true_and] at hc
  rcases hc with (⟨u, rfl⟩ | ⟨a, rfl⟩)
  · simp [cost, approval, block, pair]
  · cases a <;> simp [cost, approval, block, pair]

private theorem core_cost (s : Bool) : ∑ c ∈ approval (.core s), cost s c = 20 := by
  have hd : Disjoint (block s) (pair s) := by
    apply disjoint_left.mpr
    simp [block, pair]
  have hu : Function.Injective (Candidate.block s) := by
    intro u v h
    exact (Candidate.block.inj h).2
  have ha : Function.Injective (Candidate.pair s) := by
    intro a b h
    exact (Candidate.pair.inj h).2
  rw [approval, sum_union hd, block, pair, sum_image hu.injOn, sum_image ha.injOn]
  simp [cost, pair]

theorem force_start (s : Bool) (W : Finset Candidate) (hw : W.card = 65)
    (h : (∑ c ∈ W ∩ approval (.core s), cost s c) = 18) : ∃ a, W = omitPair s a := by
  have hone : (univ \ W).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ W), card_univ, candidate_count, hw]
  obtain ⟨z, hz⟩ := card_eq_one.mp hone
  have hwz : W = univ.erase z := by
    ext c
    have hmem := Finset.ext_iff.mp hz c
    simp at hmem
    simp [← hmem]
  have he : W ∩ approval (.core s) = (approval (.core s)).erase z := by
    rw [hwz]
    ext c
    simp
  rw [he] at h
  have hm : z ∈ approval (.core s) := by
    by_contra hn
    rw [erase_eq_of_notMem hn, core_cost] at h
    contradiction
  have ht := sum_erase_add _ (cost s) hm
  rw [h, core_cost] at ht
  have hp : z ∈ pair s := by
    by_contra hn
    simp [cost, hn] at ht
  obtain ⟨a, _, rfl⟩ := mem_image.mp hp
  exact ⟨a, hwz⟩


end LaminarConsistency
end
