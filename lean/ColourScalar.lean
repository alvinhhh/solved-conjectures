import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval

namespace ColourPatch

private theorem extend_scalar {C : Type} [DecidableEq C] (a : C → ℤ)
    (b x : Finset C) (k : ℕ) (hxb : x ⊆ b) (hlt : x.card < b.card)
    (ha : ∀ j ∈ b, -(k : ℤ) ≤ a j ∧ a j ≤ (k : ℤ))
    (hb : ∑ j ∈ b, a j = 0)
    (hx : (∑ j ∈ x, a j) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)) :
    ∃ j ∈ b \ x, (∑ l ∈ insert j x, a l) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
  have hne : (b \ x).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => (not_le_of_gt hlt) (Finset.card_le_card h)
  have hrem := Finset.sum_sdiff (f := a) hxb
  have hzero : (∑ _j ∈ b \ x, (0 : ℤ)) = 0 := by simp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
  by_cases hp : 0 ≤ ∑ j ∈ x, a j
  · have hs : (∑ j ∈ b \ x, a j) ≤ ∑ _j ∈ b \ x, (0 : ℤ) := by omega
    obtain ⟨j, hj, hjle⟩ := Finset.exists_le_of_sum_le hne hs
    change a j ≤ 0 at hjle
    obtain ⟨hjb, hjx⟩ := Finset.mem_sdiff.mp hj
    have hjlo := (ha j hjb).1
    refine ⟨j, hj, ?_⟩
    rw [Finset.sum_insert hjx, Finset.mem_Icc]
    constructor <;> omega
  · have hs : (∑ _j ∈ b \ x, (0 : ℤ)) ≤ ∑ j ∈ b \ x, a j := by omega
    obtain ⟨j, hj, hjge⟩ := Finset.exists_le_of_sum_le hne hs
    change 0 ≤ a j at hjge
    obtain ⟨hjb, hjx⟩ := Finset.mem_sdiff.mp hj
    have hjhi := (ha j hjb).2
    refine ⟨j, hj, ?_⟩
    rw [Finset.sum_insert hjx, Finset.mem_Icc]
    constructor <;> omega

theorem scalar_block {C : Type} [DecidableEq C] (a : C → ℤ) (s : Finset C) (i : C)
    (k : ℕ) (hi : i ∈ s) (ha : ∀ j ∈ s, -(k : ℤ) ≤ a j ∧ a j ≤ (k : ℤ))
    (hz : ∑ j ∈ s, a j = 0) :
    ∃ b ⊆ s, i ∈ b ∧ b.card ≤ 2 * k + 1 ∧ ∑ j ∈ b, a j = 0 := by
  let blocks := s.powerset.filter fun t => i ∈ t ∧ ∑ j ∈ t, a j = 0
  have hs : s ∈ blocks := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self s, hi, hz⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image blocks Finset.card ⟨s, hs⟩
  obtain ⟨hpow, hib, hbz⟩ := Finset.mem_filter.mp hb
  have hbs := Finset.mem_powerset.mp hpow
  refine ⟨b, hbs, hib, ?_, hbz⟩
  -- Equal sums on nested prefixes would allow removal of their difference.
  have fresh : ∀ y x : Finset C, y ⊆ x → x ⊆ b → i ∈ y → y.card < x.card →
      (∑ j ∈ y, a j) ≠ ∑ j ∈ x, a j := by
    intro y x hyx hxb hiy hlt heq
    have hd : x \ y ⊆ b := Finset.Subset.trans Finset.sdiff_subset hxb
    have hsub : b \ (x \ y) ⊆ s := Finset.Subset.trans Finset.sdiff_subset hbs
    have hmem : i ∈ b \ (x \ y) :=
      Finset.mem_sdiff.mpr ⟨hib, fun h => (Finset.mem_sdiff.mp h).2 hiy⟩
    have hsum : ∑ j ∈ b \ (x \ y), a j = 0 := by
      have h₁ := Finset.sum_sdiff (f := a) hyx
      have h₂ := Finset.sum_sdiff (f := a) hd
      omega
    have hle := hmin (b \ (x \ y))
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hmem, hsum⟩)
    have h₁ := Finset.card_sdiff_add_card_eq_card hyx
    have h₂ := Finset.card_sdiff_add_card_eq_card hd
    omega
  -- H records the distinct sums up to and including the current prefix x.
  have walk : ∀ n : ℕ, n < b.card →
      ∃ x ⊆ b, i ∈ x ∧ x.card = n + 1 ∧
        (∑ j ∈ x, a j) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) ∧
        ∃ H : Finset ℤ, H ⊆ Finset.Icc (-(k : ℤ)) (k : ℤ) ∧ H.card = n + 1 ∧
          ∀ z ∈ H, ∃ y ⊆ x, i ∈ y ∧ (∑ j ∈ y, a j) = z := by
    intro n
    induction n with
    | zero =>
      intro _
      have hai : a i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := Finset.mem_Icc.mpr (ha i hi)
      refine ⟨{i}, Finset.singleton_subset_iff.mpr hib, by simp, by simp,
        ?_, {a i}, Finset.singleton_subset_iff.mpr hai, by simp, ?_⟩
      · rw [Finset.sum_singleton]
        exact hai
      · intro z hz'
        exact ⟨{i}, Finset.Subset.refl _, by simp,
          (Finset.sum_singleton a i).trans (Finset.mem_singleton.mp hz').symm⟩
    | succ n ih =>
      intro hn
      obtain ⟨x, hxb, hix, hcx, hx, H, hH, hcH, hist⟩ := ih (by omega)
      obtain ⟨j, hj, hnew⟩ := extend_scalar a b x k hxb (by omega)
        (fun l hl => ha l (hbs hl)) hbz hx
      obtain ⟨hjb, hjx⟩ := Finset.mem_sdiff.mp hj
      have hsub : insert j x ⊆ b := Finset.insert_subset_iff.mpr ⟨hjb, hxb⟩
      have hcard := Finset.card_insert_of_notMem hjx
      have hnot : (∑ l ∈ insert j x, a l) ∉ H := by
        intro h
        obtain ⟨y, hyx, hiy, heq⟩ := hist _ h
        have hle := Finset.card_le_card hyx
        exact fresh y (insert j x) (Finset.Subset.trans hyx (Finset.subset_insert j x))
          hsub hiy (by omega) heq
      refine ⟨insert j x, hsub, Finset.mem_insert_of_mem hix, by omega, hnew,
        insert (∑ l ∈ insert j x, a l) H, Finset.insert_subset_iff.mpr ⟨hnew, hH⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, hcH]
      · intro z hz'
        rcases Finset.mem_insert.mp hz' with heq | hold
        · exact ⟨insert j x, Finset.Subset.refl _, Finset.mem_insert_of_mem hix, heq.symm⟩
        · obtain ⟨y, hyx, hiy, heq⟩ := hist z hold
          exact ⟨y, Finset.Subset.trans hyx (Finset.subset_insert j x), hiy, heq⟩
  have hpos : 0 < b.card := Finset.card_pos.mpr ⟨i, hib⟩
  obtain ⟨_, _, _, _, _, H, hH, hcH, _⟩ := walk (b.card - 1) (by omega)
  have hle := Finset.card_le_card hH
  rw [Int.card_Icc] at hle
  omega

end ColourPatch
