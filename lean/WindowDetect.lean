import GapCuts
import WindowCounts

namespace PackingCutoff

variable {n : ℕ}

theorem rank_surj (p : Perm n) {s : ℕ} (hs : 0 < s) (ht : s ≤ n) :
    ∃ i < n, rank p i = s := by
  obtain ⟨i, hi⟩ := p.surjective ⟨s-1, by omega⟩
  refine ⟨i.val, i.isLt, ?_⟩
  rw [rank_at, hi]
  exact Nat.sub_add_cancel hs

private theorem has_inversion {p q : Perm n} (h : p ≠ q) :
    ∃ x < n, ∃ y < n, rank p x < rank p y ∧ rank q y < rank q x := by
  by_contra hn
  have preserves (x y : ℕ) (hx : x < n) (hy : y < n)
      (hlt : rank p x < rank p y) : rank q x < rank q y := by
    rcases lt_trichotomy (rank q x) (rank q y) with hq | hq | hq
    · exact hq
    · have hxy := rank_inj q hx hy hq
      subst y
      exact (lt_irrefl _ hlt).elim
    · exact (hn ⟨x, hx, y, hy, hlt, hq⟩).elim
  apply h
  apply perm_ext
  intro x hx y hy
  refine ⟨preserves x y hx hy, fun hq => ?_⟩
  rcases lt_trichotomy (rank p x) (rank p y) with hp | hp | hp
  · exact hp
  · have hxy := rank_inj p hx hy hp
    subst y
    exact (lt_irrefl _ hq).elim
  · exact (lt_asymm hq (preserves y x hy hx hp)).elim

/-- Distinct permutations reverse at least one pair of consecutive ranks
of the first permutation. -/
theorem adjacent_inversion {p q : Perm n} (h : p ≠ q) :
    ∃ x < n, ∃ y < n, rank p y = rank p x + 1 ∧ rank q y < rank q x := by
  have aux (d : ℕ) : ∀ x < n, ∀ y < n, rank p x < rank p y →
      rank p y ≤ rank p x + d → rank q y < rank q x →
      ∃ a < n, ∃ b < n, rank p b = rank p a + 1 ∧ rank q b < rank q a := by
    induction d with
    | zero => intros; omega
    | succ d ih =>
      intro x hx y hy hxy hd hrev
      by_cases he : rank p y = rank p x + 1
      · exact ⟨x, hx, y, hy, he, hrev⟩
      have hn := rank_le p hy
      obtain ⟨z, hz, hpos⟩ := rank_surj p (Nat.succ_pos (rank p x)) (by omega)
      by_cases hzx : rank q z < rank q x
      · exact ⟨x, hx, z, hz, hpos, hzx⟩
      · exact ih z hz y hy (by omega) (by omega) (by omega)
  obtain ⟨x, hx, y, hy, hxy, hrev⟩ := has_inversion h
  exact aux (rank p y) x hx y hy hxy (by omega) hrev

end PackingCutoff


namespace PackingCutoff

variable {m r j : ℕ} {π : Perm (m+r)}

/-- Comparison on a half-open interval of physical positions. -/
def MatchOn {n : ℕ} (p q : Perm n) (lo hi : ℕ) : Prop :=
  ∀ x, lo ≤ x → x < hi → ∀ y, lo ≤ y → y < hi →
    (rank p x < rank p y ↔ rank q x < rank q y)

theorem subpack_congr_iff (u v : Packs m r π j) (a b : ℕ) (h : a+b ≤ j) :
    subpack u a b h = subpack v a b h ↔
    MatchOn u.val v.val (a*r) (a*r + (m+b*r)) := by
  rw [subpack_eq_iff]
  have hv := (subpack_eq_iff v a b h (subpack v a b h)).mp rfl
  constructor
  · intro hu x hx hx' y hy hy'
    have h₁ := hu (x-a*r) (by omega) (y-a*r) (by omega)
    have h₂ := hv (x-a*r) (by omega) (y-a*r) (by omega)
    simpa only [Nat.add_sub_of_le hx, Nat.add_sub_of_le hy] using h₁.trans h₂.symm
  · intro he x hx y hy
    exact (he (a*r+x) (by omega) (by omega) (a*r+y) (by omega) (by omega)).trans
      (hv x hx y hy)

theorem split_congr_iff (hj : 2 ≤ j) (u v : Packs m r π (j+1)) :
    split m r π j hj u = split m r π j hj v ↔
      MatchOn u.val v.val 0 (m+j*r) ∧
      MatchOn u.val v.val ((j-1)*r) (m+(j+1)*r) := by
  have hs : (j-1)*r + r = j*r := by
    rw [← Nat.succ_mul, show (j-1).succ = j by omega]
  have he : (j-1)*r + (m+2*r) = m+(j+1)*r := by
    rw [Nat.succ_mul j r, two_mul]
    omega
  rw [split, split, Prod.mk.injEq, subpack_congr_iff, subpack_congr_iff,
    zero_mul, zero_add, he]

/-- A collision gives a pair in the two exclusive parts of the stack
with consecutive global ranks, in one of the two possible orientations. -/
theorem split_collision (hj : 2 ≤ j)
    (h : ¬ Function.Injective (split m r π j hj)) :
    ∃ w : Packs m r π (j+1), ∃ x < (j-1)*r, ∃ y,
      m+j*r ≤ y ∧ y < m+(j+1)*r ∧
        (rank w.val x + 1 = rank w.val y ∨ rank w.val y + 1 = rank w.val x) := by
  have hit : ∃ u v, split m r π j hj u = split m r π j hj v ∧ u ≠ v := by
    by_contra hnone
    apply h
    intro u v he
    by_contra hne
    exact hnone ⟨u,v,he,hne⟩
  obtain ⟨u,v,he,hne⟩ := hit
  obtain ⟨x,hx,y,hy,hp,hq⟩ := adjacent_inversion
    (show u.val ≠ v.val from fun he => hne (Subtype.ext he))
  obtain ⟨hl,hr⟩ := (split_congr_iff hj u v).mp he
  have hnL : ¬(x < m+j*r ∧ y < m+j*r) := by
    rintro ⟨hx',hy'⟩
    exact lt_asymm hq ((hl x (Nat.zero_le _) hx' y (Nat.zero_le _) hy').mp (by omega))
  have hnR : ¬((j-1)*r ≤ x ∧ (j-1)*r ≤ y) := by
    rintro ⟨hx',hy'⟩
    exact lt_asymm hq ((hr x hx' hx y hy' hy).mp (by omega))
  have hd := Nat.mul_le_mul_right r (Nat.sub_le j 1)
  by_cases hlx : x < (j-1)*r
  · exact ⟨u,x,hlx,y,by omega,hy,Or.inl hp.symm⟩
  · exact ⟨u,y,by omega,x,by omega,hx,Or.inr hp.symm⟩

end PackingCutoff


namespace PackingCutoff
open Finset

variable {m r j : ℕ} {π : Perm (m+r)}

/-- Read a global cut in the local ranking of one window. -/
private def readCut (w : Packs m r π j) (z i : ℕ) : ℕ :=
  ((range (m+r)).filter fun a => rank w.val (i*r+a) < z).sup (rank π)

private theorem readCut_le (w : Packs m r π j) (z i : ℕ) : readCut w z i ≤ m+r := by
  apply Finset.sup_le
  intro a ha
  exact rank_le π (mem_range.mp (mem_filter.mp ha).1)

private theorem readCut_iff (w : Packs m r π j) (z : ℕ) {i a : ℕ}
    (hi : i < j) (ha : a < m+r) :
    rank π a ≤ readCut w z i ↔ rank w.val (i*r+a) < z := by
  constructor
  · intro h
    by_contra hn
    have hu : readCut w z i < rank π a := by
      apply (Finset.sup_lt_iff (rank_pos π ha)).mpr
      intro b hb
      obtain ⟨hb, hlt⟩ := mem_filter.mp hb
      exact (w.property i hi b (mem_range.mp hb) a ha).mp (by omega)
    exact (not_lt.mpr h) hu
  · intro h
    exact Finset.le_sup (f := rank π) (mem_filter.mpr ⟨mem_range.mpr ha, h⟩)

private theorem position_bound {i a : ℕ} (hi : i < j) (ha : a < m+r) :
    i*r + a < m+j*r := by
  have h := Nat.mul_le_mul_right r (show i+1 ≤ j from hi)
  rw [Nat.succ_mul] at h
  omega

private theorem readCut_next (w : Packs m r π j) {z i a : ℕ}
    (hi : i < j) (ha : a < m+r)
    (hn : z ≤ rank w.val (i*r+a))
    (hbefore : ∀ b < m+r, rank w.val (i*r+b) < rank w.val (i*r+a) →
      rank w.val (i*r+b) < z) :
    rank π a = readCut w z i + 1 := by
  have hlo := mt (readCut_iff w z hi ha).mp (not_lt.mpr hn)
  by_contra he
  obtain ⟨b,hb,hb'⟩ := rank_surj π (Nat.succ_pos (readCut w z i))
    (by have := rank_le π ha; omega)
  have ht := (w.property i hi b hb a ha).mpr (by omega)
  have := (readCut_iff w z hi hb).mpr (hbefore b hb ht)
  omega


private theorem cut_endpoint (w : Packs m r π j) {i a x y : ℕ}
    (hi : i < j) (ha : a < m+r) (hx : i*r+a = x) (hy : y < m+j*r)
    (hsep : ∀ b < m+r, i*r+b ≠ y)
    (hadj : rank w.val x + 1 = rank w.val y ∨ rank w.val y + 1 = rank w.val x) :
    rank π a = readCut w (min (rank w.val x) (rank w.val y)) i + 1 := by
  apply readCut_next w hi ha
  · rw [hx]
    exact min_le_left _ _
  · intro b hb hlt
    rw [hx] at hlt
    have hne : rank w.val (i*r+b) ≠ rank w.val y :=
      fun he => hsep b hb (rank_inj w.val (position_bound hi hb) hy he)
    omega

/-- In a collision, the first exceptional position need not be in window zero.
Discard the windows ending before its last appearance, then restrict the cut
just below the two consecutive ranks to each remaining window. -/
theorem collision_cuts (hr : 0 < r) (hj : 2 ≤ j)
    (h : ¬ Function.Injective (split m r π j hj)) :
    ∃ t, 0 < t ∧ t+2 ≤ j+1 ∧ ∃ u, RowCuts m r π t u := by
  obtain ⟨w,x,hx,y,hy,hy',hadj⟩ := split_collision hj h
  let d := x/r
  have hd : d < j-1 := (Nat.div_lt_iff_lt_mul hr).mpr hx
  have hxr : x%r < r := Nat.mod_lt _ hr
  have hxe : d*r + x%r = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hmx := Nat.mul_le_mul_right r (show d+1 ≤ j from by omega)
  rw [Nat.succ_mul] at hmx
  have hmy : y < m + (j*r + r) := by rw [← Nat.succ_mul]; exact hy'
  let t := j-d-1
  have hjt : d + (t+1) = j := by unfold t; omega
  let z := min (rank w.val x) (rank w.val y)
  let u := fun i => readCut w z (d+i)
  have hlen : t+1 ≤ j := by rw [← hjt]; exact Nat.le_add_left _ _
  refine ⟨t, by omega, Nat.succ_le_succ hlen, u, ?_, ?_, ?_, ?_⟩
  · intro i _
    exact readCut_le _ _ _
  · intro i hi a ha
    change rank π (r+a) ≤ readCut w z (d+i) ↔ rank π a ≤ readCut w z (d+(i+1))
    rw [readCut_iff w z (by omega : d+i < j+1) (by omega : r+a < m+r),
      readCut_iff w z (by omega : d+(i+1) < j+1) (by omega : a < m+r),
      ← Nat.add_assoc d i 1, Nat.succ_mul (d+i) r, Nat.add_assoc ((d+i)*r) r a]
  · refine ⟨x%r,hxr,?_⟩
    change rank π (x%r) = readCut w z d + 1
    exact cut_endpoint w (by omega : d < j+1) (by omega : x%r < m+r)
      hxe hy' (fun b hb => by omega) hadj
  · refine ⟨y-j*r,by omega,by omega,?_⟩
    change rank π (y-j*r) = readCut w z (d+(t+1)) + 1
    rw [hjt]
    have hx' : x < m+(j+1)*r := by rw [Nat.succ_mul]; omega
    have he := cut_endpoint w (by omega : j < j+1) (by omega : y-j*r < m+r)
      (Nat.add_sub_of_le (show j*r ≤ y by omega)) hx' (fun b hb => by omega) hadj.symm
    rw [min_comm] at he
    exact he

theorem Represents.detect {F : Frame m r} (hp : Represents F π)
    (j : ℕ) (hj : 2 ≤ j) (h : ¬ Function.Injective (split m r π j hj)) :
    ∃ t, 0 < t ∧ t+2 ≤ j+1 ∧ F.Walk t := by
  obtain ⟨t,ht,hj',u,hu⟩ := collision_cuts F.stride hj h
  exact ⟨t,ht,hj',hp.walk_of_cuts hu⟩

end PackingCutoff

#print axioms PackingCutoff.rank_surj
#print axioms PackingCutoff.adjacent_inversion
#print axioms PackingCutoff.subpack_congr_iff
#print axioms PackingCutoff.split_congr_iff
#print axioms PackingCutoff.split_collision
#print axioms PackingCutoff.collision_cuts
#print axioms PackingCutoff.Represents.detect
