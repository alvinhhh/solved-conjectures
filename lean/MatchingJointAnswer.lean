import JointUpper

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

/-! Concatenating hard blocks preserves the guarantee for any state law
at the start of each block, even when decisions in different blocks correlate. -/
variable {Z A B : Block} {h H F : History} {k n m : ℕ} {L M : ℝ}

theorem compose_plays (hp : Play 2 h A H) (hq : Play 2 H B F)
    (hd : Disjoint A B) : Play 2 h (A ∪ B) F := by
  induction hp with
  | done => simpa using hq
  | @step h S U i H hc hi hs _ ih =>
    have hn : i ∉ B := disjoint_left.mp hd (hs hi)
    refine .step hc hi (hs.trans subset_union_left) ?_
    rw [erase_union_distrib,erase_eq_of_notMem hn]
    exact ih hq (hd.mono_left (erase_subset ..))

def Hard (k n : ℕ) (L : ℝ) : Prop :=
  ∀ ⦃Z : Block⦄ (P : RandomPolicy Z) (h : History) (A : Block),
    A.card = n → (∀ i ∈ A, visits h i = 0) → Test P k h A L

theorem Test.follow {P : RandomPolicy Z} (u : Test P k h A L) (v : Hard k m M)
    (hd : Disjoint A B) (hb : B.card = m) (hf : ∀ i ∈ B, visits h i = 0) :
    Test P k h (A ∪ B) (L+M) := by
  obtain ⟨H,hp,hk,hl⟩ := u
  obtain ⟨F,hq,hk',hl'⟩ := v P H B hb (fun i hi =>
    (visits_out hp (disjoint_right.mp hd hi)).trans (hf i hi))
  refine ⟨F,compose_plays hp hq hd,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with ha|hb
    · rw [visits_out hq (disjoint_left.mp hd ha)]
      exact hk i ha
    exact hk' i hb
  · have same : mass P.load F A = mass P.load H A :=
      sum_congr rfl (fun i hi => hq.outside P.feasible i (disjoint_left.mp hd hi))
    rw [mass_union _ _ hd,same,card_union_of_disjoint hd,Nat.cast_add]
    linarith only [hl,hl']

theorem Hard.add (u : Hard k n L) (v : Hard k m M) : Hard k (n+m) (L+M) := by
  intro Z P h S hs hf
  obtain ⟨A,ha,ha'⟩ := exists_subset_card_eq (show n ≤ S.card by omega)
  let B := S \ A
  have hu : A ∪ B = S := union_sdiff_of_subset ha
  have hd : Disjoint A B := disjoint_sdiff
  have hb : B.card = m := by rw [show B = S \ A from rfl,card_sdiff_of_subset ha,ha',hs]; omega
  have ha0 := u P h A ha' (fun i hi => hf i (ha hi))
  rw [← hu]
  exact ha0.follow v hd hb (fun i hi => hf i (mem_sdiff.mp hi).1)

theorem hard_empty (k : ℕ) : Hard k 0 0 := by
  intro Z P h A ha _
  rw [card_eq_zero.mp ha]
  exact test_empty P k h

theorem Hard.repeat_blocks (u : Hard k n L) (q : ℕ) : Hard k (n*q) (q*L) := by
  induction q with
  | zero => simpa using hard_empty k
  | succ q ih =>
    rw [Nat.mul_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.add u

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {k n : ℕ}

theorem hard_single (hk : 1 ≤ k) : Hard k 1 0 := by
  intro Z P h A ha hf
  obtain ⟨a,rfl⟩ := card_eq_one.mp ha
  exact test_single P (by rw [hf a (mem_singleton_self _)]; exact hk)

theorem hard_pair (hk : 2 ≤ k) : Hard k 2 (1/2) := by
  intro Z P h A ha hf
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp ha
  exact test_pair P ab hk (hf a (by simp)) (hf b (by simp))

theorem hard_triple : Hard 3 3 (3/4) := by
  intro Z P h A ha hf
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ha
  have hu := hf c (by simp)
  have hw := test_three P ab ac bc (by rw [hu]; decide) (hf a (by simp)) (hf b (by simp))
  rw [vac_load,untouched P.feasible hu] at hw
  exact hw.relax (by norm_num)

theorem hard_four : Hard 3 4 (9/8) := by
  intro Z P h A ha hf
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp ha
  exact test_four P ab ac ad bc bd cd (hf a (by simp)) (hf b (by simp))
    (hf c (by simp)) (hf d (by simp))

theorem hard_five : Hard 3 5 (9/7) := by
  intro Z P h A ha hf
  obtain ⟨a,B,hb,rfl,hc⟩ := (card_eq_succ (n:=4)).mp ha
  obtain ⟨b,c,d,e,bc,bd,be,cd,ce,de,rfl⟩ := card_eq_four.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hb
  exact test_five P hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 bc bd be cd ce de
    (hf a (by simp)) (hf b (by simp)) (hf c (by simp)) (hf d (by simp)) (hf e (by simp))

theorem hard_two (n : ℕ) : Hard 2 n (lossTwo n) := by
  have hp := (hard_pair (by decide : 2 ≤ 2)).repeat_blocks (n/2)
  by_cases he : n%2 = 0
  · rw [show 2*(n/2) = n by omega,show (↑(n/2) : ℝ)*(1/2)=lossTwo n by
      unfold lossTwo; ring] at hp
    exact hp
  have hu := hp.add (hard_single (by decide : 1 ≤ 2))
  rw [show 2*(n/2)+1 = n by omega,add_zero,show (↑(n/2) : ℝ)*(1/2)=lossTwo n by
    unfold lossTwo; ring] at hu
  exact hu

private theorem append_blocks {r q b : ℕ} (he : 4*q+r = n)
    (hn : n ≠ 1) (hb : 126*(n/4)+remainder n = 126*q+b)
    {L : ℝ} (hr : Hard 3 r L) (hl : (b:ℝ) = 112*L) : Hard 3 n (lossThree n) := by
  have ht := (hard_four.repeat_blocks q).add hr
  have hv : lossThree n = (q:ℝ)*(9/8)+L := by
    rw [lossThree,ite_eq_right hn,hb,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hl]
    ring
  rwa [he,← hv] at ht

theorem hard_three (n : ℕ) : Hard 3 n (lossThree n) := by
  by_cases hn : n = 1
  · subst n
    rw [lossThree,ite_eq_left rfl]
    exact hard_single (by decide)
  by_cases ha : n%4 = 0
  · exact append_blocks (q:=n/4) (b:=0) (by omega) hn
      (by simp [remainder,ha]) (hard_empty 3) (by norm_num)
  by_cases hb : n%4 = 1
  · exact append_blocks (q:=n/4-1) (b:=144) (by omega) hn
      (by simp [remainder,hb]; omega) hard_five (by norm_num)
  by_cases hc : n%4 = 2
  · exact append_blocks (q:=n/4) (b:=56) (by omega) hn
      (by simp [remainder,hc]) (hard_pair (by decide)) (by norm_num)
  exact append_blocks (q:=n/4) (b:=84) (by omega) hn
    (by simp [remainder,ha,hb,hc]) hard_triple (by norm_num)

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {V : Block} {m n k : ℕ} {L : ℝ}

theorem Test.pad {A : Block} {P : RandomPolicy V} (t : Test P k [] A L)
    (hs : A ⊆ V) (ha : A.card = n) (ht : n ≤ m) :
    ∃ H : History, H.length = m ∧ Both k 2 V H ∧ Size n H ∧ mass P.load H V + L ≤ n := by
  obtain ⟨h,hp,hk,hu⟩ := t
  have hl : h.length = n := by simpa [ha] using hp.length
  have hb : Both k 2 A h := by
    refine ⟨hp.legal (Subset.refl _) (by simp [Legal]),?_⟩
    intro i
    by_cases hi : i ∈ A
    · exact hk i hi
    rw [visits_out hp hi,visits]
    exact Nat.zero_le _
  have hm : Matching h A := by simpa using hp.matched .nil (disjoint_empty_right A)
  obtain ⟨H,he,hB,hM,hv'⟩ := pad_rows P.feasible hb hm (m-n)
  refine ⟨H,by rw [he,hl,Nat.add_sub_of_le ht],⟨?_,hB.2⟩,⟨?_,A,hM,ha⟩,?_⟩
  · intro U hU
    exact ⟨(hB.1 U hU).1.trans hs,(hB.1 U hU).2⟩
  · intro W hw
    exact (card_le_card (subset_matching hB.1 hw)).trans ha.le
  · rw [no_access P.feasible hB.1 hs,hv']
    rwa [ha] at hu

theorem Hard.pad (hard : Hard k n L) (P : RandomPolicy V) (hv : n ≤ V.card) (ht : n ≤ m) :
    ∃ H : History, H.length = m ∧ Both k 2 V H ∧ Size n H ∧ mass P.load H V + L ≤ n := by
  obtain ⟨A,hs,ha⟩ := exists_subset_card_eq hv
  exact (hard P [] A ha (by simp [visits])).pad hs ha ht

def promise (k n : ℕ) (h : History) : Prop := Offline k h ∧ Size n h

theorem Hard.exact_rate (hard : Hard k n L) (hn : 0 < n) (hv : n ≤ V.card) (ht : n ≤ m)
    (lower : ∃ P : RandomPolicy V, ∀ h : History, h.length = m → Both k 2 V h → Size n h →
      (n:ℝ) ≤ mass P.load h V + L) :
    IsGreatest (achievable V m (promise k n)) (1-L/n) := by
  have he : (1-L/n) * n = n - L := by
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨P,hp⟩ := lower
  constructor
  · refine ⟨P,?_⟩
    intro h W hl hleg hu hm
    have hw : (W.card : ℝ) ≤ n := by exact_mod_cast hu.2.1 W hm
    rcases le_total 0 (1-L/n) with hr|hr
    · exact (mul_le_mul_of_nonneg_left hw hr).trans (he.le.trans
        (sub_le_iff_le_add.mpr (hp h hl ⟨hleg,hu.1⟩ hu.2)))
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hr (Nat.cast_nonneg _))
      (sum_nonneg fun i _ => P.feasible.lo h i)
  · rintro c ⟨Q,hq⟩
    obtain ⟨h,hl,hb,hs,hu⟩ := hard.pad Q hv ht
    obtain ⟨W,hw,hc⟩ := hs.2
    have ht' := hq h W hl hb.1 ⟨hb.2,hs⟩ hw
    rw [hc] at ht'
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n)
    rw [he]
    exact ht'.trans (le_sub_iff_add_le.mpr hu)

theorem exact_one (hn : 0 < n) (hv : n ≤ V.card) (ht : n ≤ m) :
    IsGreatest (achievable V m (promise 1 n)) 1 := by
  have hu : Hard 1 n 0 := by simpa using (hard_single (by decide : 1 ≤ 1)).repeat_blocks n
  have hp : target 1 ∈ Rand 1 2 := (exact_integral_pairs 0).1
  obtain ⟨P,hP⟩ := hp V m
  have hr : target 1 = 1 := by simp [target,penalty]
  have he : 1-(0:ℝ)/n = 1 := by simp
  rw [← he]
  refine hu.exact_rate hn hv ht ⟨P,?_⟩
  intro h hl hb hs
  obtain ⟨W,hw,hc⟩ := hs.2
  simpa only [hr,one_mul,hc,add_zero] using hP h W hl hb hw

theorem exact_two (hn : 0 < n) (hv : n ≤ V.card) (ht : n ≤ m) :
    IsGreatest (achievable V m (promise 2 n)) (1-lossTwo n/n) := by
  refine (hard_two n).exact_rate hn hv ht ⟨policy .two V,?_⟩
  intro h _ hb hs
  obtain ⟨W,hw,hc⟩ := hs.2
  simpa only [hc] using pay_two hb hw

/-- Optimal worst expected ratio when both the maximum matching size
and the limit of three appearances per offline label are announced. -/
theorem exact_three (hn : 0 < n) (hv : n ≤ V.card) (ht : n ≤ m) :
    IsGreatest (achievable V m (promise 3 n)) (1-lossThree n/n) := by
  apply (hard_three n).exact_rate hn hv ht
  by_cases he : n = 1
  · subst n
    refine ⟨Duel.half V,?_⟩
    intro h _ hb hs
    obtain ⟨W,hw,hc⟩ := hs.2
    simpa only [hc,deficit_one,lossThree,ite_true] using all_sizes hb.1 hw
  refine ⟨policy (useThree n) V,?_⟩
  intro h _ hb hs
  obtain ⟨W,hw,hc⟩ := hs.2
  simpa only [hc] using pay_three hb hw (by rwa [hc])

theorem five_ratio (hv : 5 ≤ V.card) (ht : 5 ≤ m) :
    IsGreatest (achievable V m (promise 3 5)) (26/35) := by
  have he : 1-lossThree 5/5 = 26/35 := by norm_num [lossThree,remainder]
  rw [← he]
  exact exact_three (by decide) hv ht

end
end DegreeGap.Joint
