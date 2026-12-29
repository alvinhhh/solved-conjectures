import JointBlendRule

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

/-! Two promises with exactly the same first two observations. -/
variable {V A : Block} {P : RandomPolicy V} {r s m n a b c d e : ℕ} {x y L : ℝ}

theorem residue_three (r : ℕ) : lossThree (4*r+3) = (r:ℝ)*(9/8)+3/4 := by
  have hm : (4*r+3)%4 = 3 := by omega
  have hd : (4*r+3)/4 = r := by omega
  rw [lossThree,ite_eq_right (by omega),hd,show remainder (4*r+3) = 84 by simp [remainder,hm]]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  ring

theorem Test.blocks (t : Test P 3 [] A L) (hA : A ⊆ V) (ha : A.card = n)
    (hr : InRange V m (4*r+n)) (win : Fits P m (4*r+n) x) :
    L + (r:ℝ)*(9/8) ≤ lossThree (4*r+n) + x := by
  obtain ⟨B,hs,hb⟩ := exists_subset_card_eq (show 4*r ≤ (V \ A).card by
    rw [card_sdiff_of_subset hA,ha]; have := hr.2.1; omega)
  have hd : Disjoint A B := disjoint_sdiff.mono_right hs
  have hu := t.follow (hard_four.repeat_blocks r) hd hb (by simp [visits])
  have hs' : A ∪ B ⊆ V := union_subset hA (hs.trans sdiff_subset)
  have he : (A ∪ B).card = 4*r+n := by rw [card_union_of_disjoint hd,ha,hb]; omega
  obtain ⟨H,hl,hk,hn,hb'⟩ := hu.pad hs' he hr.2.2
  linarith only [hb',win H hl hk hn]

theorem short_test (P : RandomPolicy V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Test P 3 [] {a,b,c} (vac P [{a,b}] {a} + (vac P [{b,c},{a,b}] {c} + 0)) := by
  have hu := test_single P (show visits [{b,c},{a,b}] b < 3 by simp [visits])
  rw [pair_comm b c] at hu
  have hr := hu.pair (by simp [bc.symm]) (mem_singleton_self ..) (by simp [visits,bc.symm,ac.symm])
  rw [pair_comm c b] at hr
  exact hr.pair (by simp [ab,ac]) (mem_insert_self ..) (by simp [visits])

theorem long_test (P : RandomPolicy V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    Test P 3 [] {a,b,c,d,e} (vac P [{a,b}] {a} +
      (vac P [{b,c},{a,b}] {b} + (1/2 + vac P [{b,c},{a,b}] {c}/4))) := by
  have hc : visits [{a,b}] c = 0 := by simp [visits,ac.symm,bc.symm]
  have hd : visits [{b,c},{a,b}] d = 0 := by simp [visits,ad.symm,bd.symm,cd.symm]
  have he : visits [{b,c},{a,b}] e = 0 := by simp [visits,ae.symm,be.symm,ce.symm]
  have hu := test_three P de cd.symm ce.symm (by simp [visits,ac.symm,bc.symm]) hd he
  rw [pair_comm e c,insert_comm d c] at hu
  have hl := hu.pair (by simp [bc,bd,be]) (mem_insert_self ..) (by simp [visits])
  exact hl.pair (by simp [ab,ac,ad,ae]) (mem_insert_self ..) (by simp [visits])

theorem trade_side (hr : InRange V m (4*r+3)) (hs : InRange V m (4*s+5))
    (wx : Fits P m (4*r+3) x) (wy : Fits P m (4*s+5) y)
    (hv : ({a,b,c,d,e} : Block) ⊆ V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (hi : vac P [{a,b}] {b} ≤ vac P [{a,b}] {a}) :
    3/112 ≤ 3/4*x + y := by
  have ha : ({a,b,c} : Block) ⊆ V := by
    apply Subset.trans _ hv
    simp [insert_subset_iff]
  have h3 := (short_test P ab ac bc).blocks ha
    (card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩) hr wx
  have hc : ({a,b,c,d,e} : Block).card = 5 := by
    rw [card_insert_of_notMem (by simp [ab,ac,ad,ae]),
      card_eq_four.mpr ⟨b,c,d,e,bc,bd,be,cd,ce,de,rfl⟩]
  have h5 := (long_test P ab ac ad ae bc bd be cd ce de).blocks hv hc hs wy
  rw [exceptional] at h5
  rw [residue_three] at h3
  have hu := vac_discard P [] ab
  rw [vac_start] at hu
  have ht := vac_discard P [{a,b}] bc
  have hm : vac P [{a,b}] {b,c} = vac P [{a,b}] {b} := by
    rw [pair_comm b c,vac_new P (show visits [{a,b}] c = 0 by simp [visits,ac.symm,bc.symm])]
  rw [hm] at ht
  linarith only [h3,h5,hi,hu,ht]

theorem tradeoff (hr : InRange V m (4*r+3)) (hs : InRange V m (4*s+5))
    (wx : Fits P m (4*r+3) x) (wy : Fits P m (4*s+5) y) :
    3/112 ≤ 3/4*x + y := by
  obtain ⟨A,hv,ha⟩ := exists_subset_card_eq (show 5 ≤ V.card by have := hs.2.1; omega)
  obtain ⟨a,B,hb,rfl,hc⟩ := (card_eq_succ (n:=4)).mp ha
  obtain ⟨b,c,d,e,bc,bd,be,cd,ce,de,rfl⟩ := card_eq_four.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hb
  rcases le_total (vac P [{a,b}] {b}) (vac P [{a,b}] {a}) with hi|hi
  · exact trade_side hr hs wx wy hv hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 bc bd be cd ce de hi
  rw [insert_comm a b] at hv
  rw [pair_comm a b] at hi
  exact trade_side hr hs wx wy hv (Ne.symm hb.1) bc bd be hb.2.1 hb.2.2.1 hb.2.2.2 cd ce de hi

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {V : Block} {m n : ℕ} {f : ℕ → ℝ}

theorem constraints (u : Achieves V m f) {j : ℕ}
    (hn : InRange V m n) (hj : InRange V m j)
    (hn' : n%4 = 3) (hj' : j%4 = 1 ∧ j ≠ 1) : 3/112 ≤ 3/4*f n + f j := by
  obtain ⟨P,hP⟩ := u
  have hx := hP n hn
  have hy := hP j hj
  have e : n = 4*(n/4)+3 := by omega
  have d : j = 4*(j/4-1)+5 := by omega
  exact tradeoff (r:=n/4) (s:=j/4-1) (P:=P) (m:=m)
    (by rwa [← e]) (by rwa [← d]) (by rwa [← e]) (by rwa [← d])

theorem floor_zero (u : Achieves V m f) (hn : InRange V m n) : 0 ≤ f n := by
  obtain ⟨P,hP⟩ := u
  exact (hP n hn).nonnegative hn

/-- The entire achievable region of excess losses is the upward closure
of a segment. The same policy must handle all matching sizes in range. -/
theorem frontier_iff (hv : 5 ≤ V.card) (hm : 5 ≤ m) :
    Achieves V m f ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ n, InRange V m n → frontier t n ≤ f n := by
  constructor
  · intro u
    let I := (range (m+1)).filter (fun i => i ≤ V.card ∧ i%4 = 3)
    have mem (i : ℕ) : i ∈ I ↔ i < m+1 ∧ i ≤ V.card ∧ i%4 = 3 := by
      simp only [I,mem_filter,mem_range]
    obtain ⟨j,hj,hmin⟩ := exists_min_image I f
      ⟨3,(mem 3).mpr (by omega)⟩
    obtain ⟨hj₁,hj₂,hj₃⟩ := (mem j).mp hj
    have hj' : InRange V m j := ⟨by omega,hj₂,by omega⟩
    have hz := floor_zero u hj'
    refine ⟨min (28*f j) 1,le_min (by positivity) zero_le_one,min_le_right ..,?_⟩
    intro n hn
    have h0 := floor_zero u hn
    unfold frontier
    split
    · rename_i h3
      have hν := hmin n ((mem n).mpr ⟨Nat.lt_succ_of_le hn.2.2,hn.2.1,h3⟩)
      linarith only [hν,min_le_left (28*f j) 1]
    split
    · rename_i h5
      have hu := constraints u hj' hn hj₃ h5
      rcases le_total (28*f j) 1 with he|he
      · rw [min_eq_left he]
        linarith only [hu]
      rw [min_eq_right he]
      simpa using h0
    exact h0
  · rintro ⟨t,hl,hu,hf⟩
    exact (on_frontier V m hl hu).weaken hf

def lossCosts (V : Block) (m : ℕ) : Set ℝ := {x | Achieves V m fun _ => x}

def ratioCosts (V : Block) (m : ℕ) : Set ℝ := {x | Achieves V m fun n => n*x}

theorem regret_loss (hv : 5 ≤ V.card) (hm : 5 ≤ m) :
    IsLeast (lossCosts V m) (3/196) := by
  constructor
  · refine (on_frontier V m (by norm_num : (0:ℝ) ≤ 3/7) (by norm_num)).weaken ?_
    intro n _
    unfold frontier
    split_ifs <;> norm_num
  · intro x hx
    have hu := constraints (f:=fun _ => x) hx (n:=3) (j:=5)
      (by unfold InRange; omega) ⟨by decide,hv,hm⟩ (by decide) (by decide)
    linarith only [hu]

theorem regret_ratio (hv : 5 ≤ V.card) (hm : 5 ≤ m) :
    IsLeast (ratioCosts V m) (3/812) := by
  constructor
  · refine (on_frontier V m (by norm_num : (0:ℝ) ≤ 9/29) (by norm_num)).weaken ?_
    intro n _
    unfold frontier
    split
    · have h3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      linarith only [h3]
    split
    · have h5 : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
      linarith only [h5]
    positivity
  · intro x hx
    have hu := constraints (f:=fun n => n*x) hx (n:=3) (j:=5)
      (by unfold InRange; omega) ⟨by decide,hv,hm⟩ (by decide) (by decide)
    norm_num at hu
    linarith only [hu]

end
end DegreeGap.Joint
