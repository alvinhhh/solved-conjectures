import MatchingJointAnswer

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

/-! The initial bias is forced by optimality. Here the adversary only
needs perfect tests on a chosen set and empty rows for padding. -/
variable {V A : Block} {P : RandomPolicy V} {m r a b c d e : ℕ} {L : ℝ}

def Wins (P : RandomPolicy V) (m n : ℕ) : Prop :=
  ∀ H : History, H.length = m → Both 3 2 V H → Size n H →
    (n:ℝ) ≤ mass P.load H V + lossThree n

theorem exceptional (r : ℕ) :
    lossThree (4*r+5) = (r:ℝ)*(9/8)+9/7 := by
  have hm : (4*r+5)%4 = 1 := by omega
  have hd : (4*r+5)/4 = r+1 := by omega
  rw [lossThree,ite_eq_right (by omega),hd,show remainder (4*r+5) = 18 by simp [remainder,hm]]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_ofNat]
  ring

theorem Test.ceiling (t : Test P 3 [] A L) (hA : A ⊆ V) (ha : A.card = 5)
    (hv : 4*r+5 ≤ V.card) (ht : 4*r+5 ≤ m) (win : Wins P m (4*r+5)) :
    L ≤ 9/7 := by
  obtain ⟨B,hs,hb⟩ := exists_subset_card_eq (show 4*r ≤ (V \ A).card by
    rw [card_sdiff_of_subset hA]; omega)
  have hd : Disjoint A B := disjoint_sdiff.mono_right hs
  have hu := t.follow (hard_four.repeat_blocks r) hd hb (by simp [visits])
  have hs' : A ∪ B ⊆ V := union_subset hA (hs.trans sdiff_subset)
  have he : (A ∪ B).card = 4*r+5 := by rw [card_union_of_disjoint hd,ha,hb]; omega
  obtain ⟨H,hl,hk,hn,hb'⟩ := hu.pad hs' he ht
  have hh := win H hl hk hn
  rw [exceptional] at hh
  linarith only [hh,hb']

def CeilFive (P : RandomPolicy V) (A : Block) : Prop :=
  ∀ {L : ℝ}, Test P 3 [] A L → L ≤ 9/7

theorem force_first (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (w : CeilFive P {a,b,c,d,e}) :
    vac P [{a,b}] {a} = 1/2 ∧ vac P [{a,b}] {b} = 1/2 := by
  have hc : visits [{a,b}] c = 0 := by simp [visits,ac.symm,bc.symm]
  have hd : visits [{a,b}] d = 0 := by simp [visits,ad.symm,bd.symm]
  have he : visits [{a,b}] e = 0 := by simp [visits,ae.symm,be.symm]
  have hl := test_switch P bc bd be cd ce de (by simp [visits]) hc hd he
  have hr := test_switch P ac ad ae cd ce de (by simp [visits]) hc hd he
  have l := w (hl.pair (by simp [ab,ac,ad,ae]) (mem_insert_self ..) (by simp [visits]))
  rw [pair_comm a b] at hr
  have rr := hr.pair (by simp [ab.symm,bc,bd,be]) (mem_insert_self ..) (by simp [visits])
  rw [insert_comm b a,pair_comm b a] at rr
  have u := w rr
  have t := vac_discard P [] ab
  rw [vac_start] at t
  constructor <;> linarith only [l,u,t]

theorem force_second (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (w : CeilFive P {a,b,c,d,e}) :
    vac P [{b,c},{a,b}] {b} = 3/14 ∧ vac P [{b,c},{a,b}] {c} = 2/7 := by
  have hf := force_first ab ac ad ae bc bd be cd ce de w
  have hc : visits [{a,b}] c = 0 := by simp [visits,ac.symm,bc.symm]
  have hd : visits [{b,c},{a,b}] d = 0 := by simp [visits,ad.symm,bd.symm,cd.symm]
  have he : visits [{b,c},{a,b}] e = 0 := by simp [visits,ae.symm,be.symm,ce.symm]
  have hu := test_three P de cd.symm ce.symm (by simp [visits,ac.symm,bc.symm]) hd he
  rw [pair_comm e c,insert_comm d c] at hu
  have hl := hu.pair (by simp [bc,bd,be]) (mem_insert_self ..) (by simp [visits])
  have hr := test_unused P bd be de (by simp [visits]) hd he
  rw [pair_comm b c] at hr
  have hr' := hr.pair (by simp [bc.symm,cd,ce]) (mem_insert_self ..)
    (by rw [hc]; decide)
  rw [insert_comm c b,pair_comm c b] at hr'
  have l := w (hl.pair (by simp [ab,ac,ad,ae]) (mem_insert_self ..) (by simp [visits]))
  have u := w (hr'.pair (by simp [ab,ac,ad,ae]) (mem_insert_self ..) (by simp [visits]))
  have t := vac_discard P [{a,b}] bc
  have hx : vac P [{a,b}] {b,c} = 1/2 := by
    rw [pair_comm b c,vac_new P hc,hf.2]
  rw [hx] at t
  constructor <;> linarith only [l,u,t,hf.1]

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {V : Block} {P : RandomPolicy V} {m r a b c d e : ℕ}

/-- An attaining policy has forced marginals on two overlapping opening
pairs for every size 5, 9, 13 and so on. Of the mass 1/2 free at b, it uses
2/7 in the second row, hence the conditional probability is 4/7. -/
theorem forced_marginals (hv : 4*r+5 ≤ V.card) (ht : 4*r+5 ≤ m)
    (win : Wins P m (4*r+5)) (hs : ({a,b,c,d,e} : Block) ⊆ V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    vac P [{a,b}] {a} = 1/2 ∧ vac P [{a,b}] {b} = 1/2 ∧
    vac P [{b,c},{a,b}] {b} = 3/14 ∧ vac P [{b,c},{a,b}] {c} = 2/7 := by
  have ha : ({a,b,c,d,e} : Block).card = 5 := by
    rw [card_insert_of_notMem (by simp [ab,ac,ad,ae]),
      card_eq_four.mpr ⟨b,c,d,e,bc,bd,be,cd,ce,de,rfl⟩]
  have w : CeilFive P {a,b,c,d,e} := fun t => t.ceiling hs ha hv ht win
  obtain ⟨ha',hb⟩ := force_first ab ac ad ae bc bd be cd ce de w
  exact ⟨ha',hb,force_second ab ac ad ae bc bd be cd ce de w⟩

theorem forced_coin (hv : 4*r+5 ≤ V.card) (ht : 4*r+5 ≤ m)
    (win : Wins P m (4*r+5)) (hs : ({a,b,c,d,e} : Block) ⊆ V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    (P.load [{b,c},{a,b}] b - P.load [{a,b}] b) / vac P [{a,b}] {b,c} = 4/7 := by
  have hf := forced_marginals hv ht win hs ab ac ad ae bc bd be cd ce de
  have hc : visits [{a,b}] c = 0 := by simp [visits,ac.symm,bc.symm]
  have he : vac P [{a,b}] {b,c} = 1/2 := by
    rw [pair_comm b c,vac_new P hc,hf.2.1]
  rw [he]
  simp only [vac_load] at hf
  linarith only [hf.2.1,hf.2.2.1]

/-- The unmodified Half-Half policy is strictly suboptimal here. -/
theorem half_fails (hv : 4*r+5 ≤ V.card) (ht : 4*r+5 ≤ m)
    (hs : ({a,b,c,d,e} : Block) ⊆ V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    ¬ Wins (Duel.half V) m (4*r+5) := by
  intro win
  have hf := forced_marginals hv ht win hs ab ac ad ae bc bd be cd ce de
  have hu : ({b,c} : Block) ⊆ V := insert_subset (hs (by simp))
    (singleton_subset_iff.mpr (hs (by simp)))
  have he := (free_joint [{a,b}] hu bc).trans (free_joint_right [{a,b}] hu bc).symm
  unfold Duel.free at he
  linarith only [he,hf.2.2.1,hf.2.2.2]

end
end DegreeGap.Joint
