import DisjointTriple
import DisjointRoom
import DisjointUnique

/-! Every given ordinary factorization with three or more nontrivial blocks
can be made disjoint by a choice of the successive translations. -/
namespace DisjointFactors
variable {G : Type*} [Group G] [Fintype G]

private theorem separate (L : List (Finset G))
    (hlen : 3 ≤ (sizes L).length) (hs : ∀ a ∈ sizes L, 1 < a)
    (hp : (sizes L).prod = Fintype.card G) (hu : UniqueProducts L) :
    ∃ (T : List (Finset G)) (g v : G), T.Pairwise Disjoint ∧ Shifted g L T v := by
  rcases room_or_exception hlen hs with h | ⟨c, hc, hl⟩
  · rw [hp] at h
    obtain ⟨T, v, hd, _, hm⟩ := greedy L 1 ∅ 0 (by simp) h
    exact ⟨T, 1, v, hd, hm⟩
  · match L with
    | [A,B,C] =>
      simp [sizes] at hl
      obtain ⟨ha, hb, hd⟩ := hl
      simp only [sizes, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Nat.mul_one] at hp
      exact triple A B C (by omega) (by omega) (by omega) hp hu
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [sizes] at hl

theorem disjoint_translation (L : List (Finset G))
    (hlen : 3 ≤ (sizes L).length) (hs : ∀ a ∈ sizes L, 1 < a)
    (hp : (sizes L).prod = Fintype.card G) (hu : UniqueProducts L) :
    ∃ (T : List (Finset G)) (g v : G), sizes T = sizes L ∧ Shifted g L T v ∧ Complete T := by
  obtain ⟨T, g, v, hd, hm⟩ := separate L hlen hs hp hu
  have ht := shifted_sizes hm
  refine ⟨T, g, v, ht, hm, hd, unique_of_cover (by rw [ht, hp]) ?_⟩
  intro x
  have hr : Represents L (g⁻¹*x*v⁻¹) := (hu _).exists
  simpa [mul_assoc] using shifted_product hm _ hr

theorem of_ordinary (L : List (Finset G)) (hlen : 3 ≤ (sizes L).length)
    (hs : ∀ a ∈ sizes L, 1 < a) (hp : (sizes L).prod = Fintype.card G)
    (hr : ∀ x, Represents L x) :
    ∃ T : List (Finset G), sizes T = sizes L ∧ Complete T := by
  obtain ⟨T, _, _, ht, _, hc⟩ :=
    disjoint_translation L hlen hs hp (unique_of_cover hp hr)
  exact ⟨T, ht, hc⟩

end DisjointFactors
