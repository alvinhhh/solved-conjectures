import TripleSchedule
import TripleFormula
import TripleSaving

set_option autoImplicit false
set_option warningAsError true

namespace TripleGame
open BobGame
open PoolSavings (hsum oddCount)

/-- Alice first opens a singleton. The scheduled play then forces
a bound for each allowed prefix separately. -/
theorem prefix_upper (s : Scores) (a : ℕ) (L : List ℕ) (ha : 1 ≤ a)
    (hm : Bulk ↑L) (tr : 3 ∈ L) (ord : L.Pairwise (· ≥ ·))
    (j : ℕ) (hj : j < prefixCount L) :
    a + L.length + s.A (board a ↑L) 0 ≤ prefixCost a L j := by
  have room := index_room tr hj
  have hlen : 2 ≤ (L.drop j).length := by rw [List.length_drop]; omega
  have hwide := tall_take L j ord ((prefix_range L j).mp hj).2
  have hrest : ∀ r ∈ L.drop j, 3 ≤ r := by
    intro r hr
    exact hm r (Multiset.mem_coe.mpr (List.mem_of_mem_drop hr))
  have hb := b_schedule s (a-1) (charge a (L.take j).sum) (L.take j) (L.drop j)
    hlen hwide hrest (by rwa [List.take_append_drop]) (by unfold charge; omega)
  rw [List.take_append_drop, List.length_take, min_eq_left (by omega : j ≤ L.length)] at hb
  have h := s.a_open 1 _ 0 (by decide) (board_good (a-1) hm)
  have he : 1 ::ₘ board (a-1) ↑L = board a ↑L := by
    rw [board, board, ← Multiset.cons_add, ← Multiset.replicate_succ, Nat.sub_add_cancel ha]
  rw [he, Nat.sub_self, Nat.add_zero] at h
  unfold prefixCost
  omega

theorem value_upper (s : Scores) (a : ℕ) (L : List ℕ) (ha : 1 ≤ a)
    (hm : Bulk ↑L) (tr : 3 ∈ L) (ord : L.Pairwise (· ≥ ·)) :
    a + L.length + s.A (board a ↑L) 0 ≤ formula a L := by
  rw [le_formula]
  refine ⟨?_, prefix_upper s a L ha hm tr ord⟩
  have live : (↑L : Parts) ≠ 0 := by
    intro he
    have h : 3 ∈ (↑L : Parts) := Multiset.mem_coe.mpr tr
    rw [he] at h
    exact Multiset.notMem_zero _ h
  have save := savings s a ↑L ha hm live
  change s.A (board a ↑L) 0 + _ ≤ _ at save
  unfold parityCost
  change _ ≤ a + L.length + _ - _
  omega

theorem value_lower (s : Scores) (a : ℕ) (L : List ℕ) (ha : 1 ≤ a)
    (hm : Bulk ↑L) (tr : 3 ∈ L) :
    formula a L ≤ a + L.length + s.A (board a ↑L) 0 := by
  obtain ⟨hp, pref⟩ := (le_formula a L (formula a L)).mp le_rfl
  unfold parityCost at hp
  have c : (↑L : Parts).card = L.length := rfl
  rw [c] at hp
  have ht := tall_triple (Multiset.mem_coe.mpr tr)
  rw [c] at ht
  rcases phase_break s a 0 ↑L hm with
    rush | ⟨x, b, e, Y, N, he, eq, hy, hn, bal, cost⟩
  · rw [c] at rush
    by_cases h : 2 ≤ L.length
    · specialize pref 0 ((prefix_range _ _).mpr ⟨h, Or.inl rfl⟩)
      simp only [prefixCost, charge, List.take_zero, List.sum_nil] at pref
      omega
    · have hlen : (↑L : Parts).card = 1 := by omega
      have eq := Multiset.cons_erase (Multiset.mem_coe.mpr tr)
      have h0 := Multiset.card_cons 3 ((↑L : Parts).erase 3)
      rw [eq, hlen] at h0
      have hz : (↑L : Parts).erase 3 = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hz] at eq
      have hh : hsum ↑L = 1 := by rw [← eq]; rfl
      omega
  rcases bob_boundary s b N hn with hpar | hlarge
  · have h := parity_start hy he bal cost hpar
    rw [← eq] at h
    omega
  · obtain ⟨t, j, f, tallT, _, hj, sp, sz⟩ := hlarge
    have more : j < tall ↑L := by rw [eq, tall_add]; omega
    have room : j + 2 ≤ L.length := by omega
    specialize pref j ((prefix_range _ _).mpr ⟨by omega, Or.inr more⟩)
    have cut := cut_bound t j L
    have hc := spill_charge (t := t) (by omega) hy
    rw [eq, spill_add] at cut
    have hl : L.length = Y.card + N.card := by rw [← c, eq, Multiset.card_add]
    unfold prefixCost charge at pref
    omega

end TripleGame
