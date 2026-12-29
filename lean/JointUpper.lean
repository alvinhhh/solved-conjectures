import JointLower

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

/-! An obstruction is a fixed continuation selected from the policy's
unconditional state laws. The choice never sees a realized random move. -/
variable {Z S U : Block} {P : RandomPolicy Z} {h H : History}
  {i j k : ℕ} {L M : ℝ}

def Test (P : RandomPolicy Z) (k : ℕ) (h : History) (S : Block) (L : ℝ) : Prop :=
  ∃ H, Play 2 h S H ∧ (∀ i ∈ S, visits H i ≤ k) ∧ mass P.load H S + L ≤ S.card

theorem visits_out (e : Play 2 h S H) (hi : i ∉ S) : visits H i = visits h i := by
  induction e with
  | done => rfl
  | @step h S U j _ _ _ hs _ ih =>
    exact (ih (fun hj => hi (mem_erase.mp hj).2)).trans
      (by rw [visits,ite_eq_right (show i ∉ U from fun he => hi (hs he))])

theorem Test.relax (w : Test P k h S L) (le : M ≤ L) : Test P k h S M := by
  obtain ⟨H,hp,hk,hb⟩ := w
  exact ⟨H,hp,hk,le_trans (add_le_add le_rfl le) hb⟩

theorem test_empty (P : RandomPolicy Z) (k : ℕ) (h : History) : Test P k h ∅ 0 :=
  ⟨h,.done _,by simp,by simp [mass]⟩

theorem Test.first (w : Test P k (U::h) S L) (hi : i ∈ U) (hn : i ∉ S)
    (hs : U ⊆ insert i S) (hu : U.card ≤ 2) (ht : visits h i < k) :
    Test P k h (insert i S) (vac P (U::h) {i} + L) := by
  obtain ⟨H,hp,hk,hb⟩ := w
  refine ⟨H,.step hu hi hs (by rwa [erase_insert hn]),?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · rw [visits_out hp hn,visits,ite_eq_left hi]
      exact ht
    exact hk a ha
  · rw [show mass P.load H (insert i S) = P.load H i + mass P.load H S from
      sum_insert hn,hp.outside P.feasible i hn,card_insert_of_notMem hn,
      Nat.cast_add,Nat.cast_one,vac_load]
    linarith only [hb]

theorem test_single (P : RandomPolicy Z) (hi : visits h i < k) : Test P k h {i} 0 := by
  have he := (test_empty P k ({i}::h)).first (mem_singleton_self i)
    (notMem_empty i) (by simp) (by simp) hi
  exact he.relax (by rw [vac_load]; linarith only [P.feasible.hi ({i}::h) i])

theorem Test.pair (w : Test P k ({i,j}::h) S L) (hi : i ∉ S) (hj : j ∈ S)
    (ht : visits h i < k) :
    Test P k h (insert i S) (vac P ({i,j}::h) {i} + L) := by
  refine w.first (mem_insert_self ..) hi
    (insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr (mem_insert_of_mem hj))) ?_ ht
  exact card_insert_le .. |>.trans (by simp)

theorem vac_new (P : RandomPolicy Z) (hi : visits h i = 0) (S : Block) :
    vac P h (insert i S) = vac P h S := by
  refine le_antisymm (vac_le P h (subset_insert ..)) ?_
  have hu : vac P h S ≤ vac P h (insert i S) + P.load h i := by
    unfold vac RandomPolicy.load RandomPolicy.avg
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro B hb
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg h B hb)
    by_cases he : i ∈ B <;> by_cases hd : Disjoint S B <;>
      simp [clearSet,disjoint_insert_left,he,hd]
  rwa [untouched P.feasible hi,add_zero] at hu

theorem vac_fresh_pair (P : RandomPolicy Z) (hi : visits h i = 0)
    (hj : visits h j = 0) : vac P h {i,j} = 1 := by
  rw [vac_new P hi,vac_load,untouched P.feasible hj,sub_zero]

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {Z S : Block} {P : RandomPolicy Z} {h : History}
  {a b c d e i j k : ℕ} {L M X : ℝ}

theorem test_branch (ne : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (ri : visits h i < k) (rj : visits h j < k)
    (left : Test P k ({i,j}::h) (insert j S) L)
    (right : Test P k ({i,j}::h) (insert i S) M)
    (target : X ≤ vac P ({i,j}::h) {i} + L ∨ X ≤ vac P ({i,j}::h) {j} + M) :
    Test P k h (insert i (insert j S)) X := by
  rcases target with ht|ht
  · exact (left.pair (by simp [ne,hi]) (mem_insert_self ..) ri).relax ht
  rw [insert_comm i j]
  rw [pair_comm i j] at right ht
  exact (right.pair (by simp [ne.symm,hj]) (mem_insert_self ..) rj).relax ht

/-- Whichever endpoint is left free with larger marginal is retired. -/
theorem test_last (P : RandomPolicy Z) (ne : i ≠ j)
    (ri : visits h i + 2 ≤ k) (rj : visits h j + 2 ≤ k) :
    Test P k h {i,j} (vac P h {i,j} / 2) := by
  refine test_branch (S:=∅) ne (notMem_empty i) (notMem_empty j)
    (by omega) (by omega) (test_single P ?_) (test_single P ?_) ?_
  · rw [visits,ite_eq_left (mem_insert_of_mem (mem_singleton_self _))]; omega
  · rw [visits,ite_eq_left (mem_insert_self ..)]; omega
  · by_cases he : vac P h {i,j} / 2 ≤ vac P ({i,j}::h) {i} + 0
    · exact Or.inl he
    exact Or.inr (by linarith only [he,vac_discard P h ne])

/-- Two fresh labels can charge one half and a quarter of an older
label's vacancy. No independence is assumed for the policy. -/
theorem test_three (P : RandomPolicy Z) (cd : c ≠ d) (ca : c ≠ a) (da : d ≠ a)
    (ra : visits h a ≤ 1) (rc : visits h c = 0) (rd : visits h d = 0) :
    Test P 3 h {c,d,a} (1/2 + vac P h {a}/4) := by
  have ha : visits ({c,d}::h) a + 2 ≤ 3 := by
    rw [visits,ite_eq_right (show a ∉ ({c,d} : Block) by simp [ca.symm,da.symm])]
    omega
  have hc : visits ({c,d}::h) c + 2 ≤ 3 := by simp [visits,rc]
  have hd : visits ({c,d}::h) d + 2 ≤ 3 := by simp [visits,rd]
  refine test_branch cd (by simp [ca]) (by simp [da]) (by omega) (by omega)
    (test_last P da hd ha) (test_last P ca hc ha) ?_
  have hm := vac_discard P h cd
  rw [vac_fresh_pair P rc rd] at hm
  have hj := vac_survives P h cd (S:={a}) (by simp [ca.symm,da.symm])
  rw [vac_new P rc,vac_new P rd] at hj
  by_cases he : 1/2 + vac P h {a}/4 ≤ vac P ({c,d}::h) {c} + vac P ({c,d}::h) {d,a}/2
  · exact Or.inl he
  exact Or.inr (by linarith only [he,hm,hj])

theorem test_four (P : RandomPolicy Z) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ra : visits h a = 0) (rb : visits h b = 0)
    (rc : visits h c = 0) (rd : visits h d = 0) :
    Test P 3 h {a,b,c,d} (9/8) := by
  have hc : visits ({a,b}::h) c = 0 := by simp [visits,ac.symm,bc.symm,rc]
  have hd : visits ({a,b}::h) d = 0 := by simp [visits,ad.symm,bd.symm,rd]
  have hl := test_three P cd bc.symm bd.symm (by simp [visits,rb]) hc hd
  have hr := test_three P cd ac.symm ad.symm (by simp [visits,ra]) hc hd
  rw [pair_comm d b,insert_comm c b] at hl
  rw [pair_comm d a,insert_comm c a] at hr
  refine test_branch ab (by simp [ac,ad]) (by simp [bc,bd])
    (by omega) (by omega) hl hr ?_
  have hm := vac_discard P h ab
  rw [vac_fresh_pair P ra rb] at hm
  by_cases he : 9/8 ≤ vac P ({a,b}::h) {a} + (1/2 + vac P ({a,b}::h) {b}/4)
  · exact Or.inl he
  exact Or.inr (by linarith only [he,hm])

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {Z : Block} {h : History} {a b c d e k : ℕ}

theorem test_pair (P : RandomPolicy Z) (ab : a ≠ b) (hk : 2 ≤ k)
    (ra : visits h a = 0) (rb : visits h b = 0) :
    Test P k h {a,b} (1/2) := by
  have ht := test_last P ab (h:=h) (k:=k) (by omega) (by omega)
  rwa [vac_fresh_pair P ra rb] at ht

theorem test_unused (P : RandomPolicy Z) (ad : a ≠ d) (ae : a ≠ e) (de : d ≠ e)
    (ra : visits h a < 3) (rd : visits h d = 0) (re : visits h e = 0) :
    Test P 3 h {a,d,e} (1/2) := by
  have ht := test_pair P de (by decide : 2 ≤ 3) (h:={a}::h)
    (by simp [visits,ad.symm,rd]) (by simp [visits,ae.symm,re])
  have hs := ht.first (mem_singleton_self a) (by simp [ad,ae]) (by simp) (by simp) ra
  exact hs.relax (by rw [vac_load]; linarith only [P.feasible.hi ({a}::h) a])

/-- An old survivor meets a fresh label. The adversary compares retiring
the survivor and testing the new label against retiring the new label. -/
theorem test_switch (P : RandomPolicy Z) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (ra : visits h a ≤ 1) (rc : visits h c = 0)
    (rd : visits h d = 0) (re : visits h e = 0) :
    Test P 3 h {a,c,d,e} (1/2 + 4/7 * vac P h {a}) := by
  have hd : visits ({a,c}::h) d = 0 := by simp [visits,ad.symm,cd.symm,rd]
  have he : visits ({a,c}::h) e = 0 := by simp [visits,ae.symm,ce.symm,re]
  have hl := test_three P de cd.symm ce.symm (by simp [visits,rc]) hd he
  rw [pair_comm e c,insert_comm d c] at hl
  have hr := test_unused P ad ae de (by rw [visits,ite_eq_left (mem_insert_self ..)]; omega)
    hd he
  refine test_branch ac (by simp [ad,ae]) (by simp [cd,ce]) (by omega) (by omega) hl hr ?_
  have hm := vac_discard P h ac
  have hf : vac P h {a,c} = vac P h {a} := by rw [pair_comm a c,vac_new P rc]
  rw [hf] at hm
  by_cases hc : 1/2 + 4/7 * vac P h {a} ≤ vac P ({a,c}::h) {c} + 1/2
  · exact Or.inr hc
  exact Or.inl (by linarith only [hm,hc])

theorem test_five (P : RandomPolicy Z) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (ra : visits h a = 0) (rb : visits h b = 0) (rc : visits h c = 0)
    (rd : visits h d = 0) (re : visits h e = 0) :
    Test P 3 h {a,b,c,d,e} (9/7) := by
  have hc : visits ({a,b}::h) c = 0 := by simp [visits,ac.symm,bc.symm,rc]
  have hd : visits ({a,b}::h) d = 0 := by simp [visits,ad.symm,bd.symm,rd]
  have he : visits ({a,b}::h) e = 0 := by simp [visits,ae.symm,be.symm,re]
  have hl := test_switch P bc bd be cd ce de (by simp [visits,rb]) hc hd he
  have hr := test_switch P ac ad ae cd ce de (by simp [visits,ra]) hc hd he
  refine test_branch ab (by simp [ac,ad,ae]) (by simp [bc,bd,be]) (by omega) (by omega) hl hr ?_
  have hm := vac_discard P h ab
  rw [vac_fresh_pair P ra rb] at hm
  by_cases hz : 9/7 ≤ vac P ({a,b}::h) {a} + (1/2 + 4/7 * vac P ({a,b}::h) {b})
  · exact Or.inl hz
  exact Or.inr (by linarith only [hm,hz])

end
end DegreeGap.Joint
