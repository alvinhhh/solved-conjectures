import GapFrame

namespace PackingCutoff
namespace Frame

variable {m r : ℕ} (F : Frame m r)

theorem p_range {i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) :
    F.p i ∈ Set.Icc 1 (m+r) := by
  have := F.p_bounds (by omega : i ≤ m+1)
  exact ⟨by omega, by omega⟩

theorem q_range {i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) :
    F.q i ∈ Set.Icc 1 (m+r) := by
  have := F.q_bounds (by omega : i ≤ m+1)
  exact ⟨by omega, by omega⟩

theorem prefix_pos {i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) : F.pos (F.p i) < m := by
  have h : F.pos (F.q i) < m+r := F.bij.1 (F.q_range hi hm)
  rw [F.step i hi hm] at h
  omega

theorem shared {a : ℕ} (ha : a < m) :
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ F.pos (F.p i) = a ∧ F.pos (F.q i) = r+a := by
  let f : Fin m → Fin m := fun i =>
    ⟨F.pos (F.p (i.val+1)), F.prefix_pos (Nat.succ_pos _) i.isLt⟩
  have hf : Function.Injective f := by
    intro x y he
    have h : F.p (x.val+1) = F.p (y.val+1) :=
      F.bij.2.1 (F.p_range (Nat.succ_pos _) x.isLt)
        (F.p_range (Nat.succ_pos _) y.isLt) (congrArg Fin.val he)
    apply Fin.ext
    rcases le_total x.val y.val with hle | hle
    · have := climb F.pinc (show x.val+1 ≤ y.val+1 by omega) (by omega)
      omega
    · have := climb F.pinc (show y.val+1 ≤ x.val+1 by omega) (by omega)
      omega
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩).2 ⟨a,ha⟩
  have hp : F.pos (F.p (i.val+1)) = a := congrArg Fin.val hi
  exact ⟨i.val+1, Nat.succ_pos _, i.isLt, hp, by
    rw [F.step _ (Nat.succ_pos _) i.isLt, hp, Nat.add_comm]⟩

end Frame

namespace Represents

variable {m r : ℕ} {F : Frame m r} {π : Perm (m+r)} (hπ : Represents F π)

include hπ

theorem at_pos {s : ℕ} (hs : s ∈ Set.Icc 1 (m+r)) : rank π (F.pos s) = s := by
  have hx : F.pos s < m+r := F.bij.1 hs
  exact F.bij.2.1 ⟨rank_pos _ hx, rank_le _ hx⟩ hs (hπ _ hx)

theorem aligned {a : ℕ} (ha : a < m) :
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ rank π a = F.p i ∧ rank π (r+a) = F.q i := by
  obtain ⟨i, hi, hm, hp, hq⟩ := F.shared ha
  refine ⟨i, hi, hm, ?_, ?_⟩
  · rw [← hp]
    exact hπ.at_pos (F.p_range hi hm)
  · rw [← hq]
    exact hπ.at_pos (F.q_range hi hm)

/-- Common positions have identical membership in the selected initial
segments precisely when both cuts have the same gap index. -/
theorem match_iff {x y a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (hx : InGap F.q a x) (hy : InGap F.p b y) :
    (∀ i < m, rank π (r+i) ≤ x ↔ rank π i ≤ y) ↔ a = b := by
  have eq (j : ℕ) (hj : 1 ≤ j) (hm : j ≤ m) :
      rank π (r+F.pos (F.p j)) = F.q j ∧ rank π (F.pos (F.p j)) = F.p j := by
    rw [Nat.add_comm r, ← F.step j hj hm]
    exact ⟨hπ.at_pos (F.q_range hj hm), hπ.at_pos (F.p_range hj hm)⟩
  constructor
  · intro same
    have h (j : ℕ) (hj : 1 ≤ j) (hm : j ≤ m) : j ≤ a ↔ j ≤ b := by
      have hc := same (F.pos (F.p j)) (F.prefix_pos hj hm)
      rw [(eq j hj hm).1, (eq j hj hm).2, Frame.gap_index F.qinc ha hx j (by omega),
        Frame.gap_index F.pinc hb hy j (by omega)] at hc
      exact hc
    rcases lt_trichotomy a b with hab | hab | hab
    · exact ((not_le.mpr hab) ((h b (by omega) hb).mpr le_rfl)).elim
    · exact hab
    · exact ((not_le.mpr hab) ((h a (by omega) ha).mp le_rfl)).elim
  · rintro rfl i hi
    obtain ⟨j, _, hj, hp, hq⟩ := hπ.aligned hi
    rw [hp, hq, Frame.gap_index F.qinc ha hx j (by omega),
      Frame.gap_index F.pinc ha hy j (by omega)]

theorem first_missing {a z : ℕ} (ha : a ≤ m)
    (hg : InGap F.q a z) {x : ℕ} (hx : x < r) (hr : rank π x = z+1) :
    F.Starts a := by
  refine ⟨ha, ?_⟩
  have ht := hg.2
  have hl := hg.1
  by_contra hn
  have he : F.q (a+1) = z+1 := by omega
  have hpos := hπ x (by omega)
  rw [hr, ← he] at hpos
  rcases Nat.eq_or_lt_of_le ha with h | h
  · rw [h, F.qtop] at he
    have := rank_le π (by omega : x < m+r)
    omega
  · rw [F.step _ (Nat.succ_pos _) h] at hpos
    omega

theorem last_missing {a z : ℕ} (ha : a ≤ m)
    (hg : InGap F.p a z) {y : ℕ} (hy : m ≤ y) (hy' : y < m+r) (hr : rank π y = z+1) :
    F.Ends a := by
  refine ⟨ha, ?_⟩
  have ht := hg.2
  have hl := hg.1
  by_contra hn
  have he : F.p (a+1) = z+1 := by omega
  have hpos := hπ y hy'
  rw [hr, ← he] at hpos
  rcases Nat.eq_or_lt_of_le ha with h | h
  · rw [h, F.ptop] at he
    have := rank_le π hy'
    omega
  · have := F.prefix_pos (i := a+1) (Nat.succ_pos _) h
    omega

end Represents
end PackingCutoff

#print axioms PackingCutoff.Frame.p_range
#print axioms PackingCutoff.Frame.q_range
#print axioms PackingCutoff.Frame.prefix_pos
#print axioms PackingCutoff.Frame.shared
#print axioms PackingCutoff.Represents.at_pos
#print axioms PackingCutoff.Represents.aligned
#print axioms PackingCutoff.Represents.match_iff
#print axioms PackingCutoff.Represents.first_missing
#print axioms PackingCutoff.Represents.last_missing
