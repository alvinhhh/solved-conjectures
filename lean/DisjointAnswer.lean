import DisjointCover
import DisjointOrdinary

/-! Complete factorizations in the ordered sizes of Kabenyuk's Question 7. -/
namespace DisjointFactors

theorem supersolvable {G : Type*} [Group G] [Fintype G] (h : Supersolvable G)
    (l : List ℕ) (hlen : 3 ≤ l.length) (hs : ∀ m ∈ l, 1 < m)
    (hc : l.prod = Fintype.card G) :
    ∃ L : List (Finset G), sizes L = l ∧ Complete L := by
  obtain ⟨L, hL, hr⟩ := ordinary h l hc
  subst l
  exact of_ordinary L hlen hs hc hr

end DisjointFactors
