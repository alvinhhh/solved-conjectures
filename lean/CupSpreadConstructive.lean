import CupSpreadBounds

namespace CupSpread

def Transfer {k : ℕ} (a : State k) (i j : Fin k) : State k :=
  fun t => if t=i then 2*a i else if t=j then a j-a i else a t

theorem transfer_receipt {k : ℕ} (a : State k) (i j : Fin k) :
    Transfer a i j i=2*a i := by simp [Transfer]

theorem transfer_donor {k : ℕ} (a : State k) {i j : Fin k} (hij : i≠j) :
    Transfer a i j j=a j-a i := by simp [Transfer, Ne.symm hij]

theorem transfer_other {k : ℕ} (a : State k) {i j t : Fin k}
    (hti : t≠i) (htj : t≠j) : Transfer a i j t=a t := by
  simp [Transfer,hti,htj]

theorem transfer_move {k : ℕ} (a : State k) {i j : Fin k}
    (hij : i≠j) (hlt : a i<a j) : Move a (Transfer a i j) := by
  exact ⟨i,j,hij,hlt,rfl⟩

theorem reach_trans {k : ℕ} {a b c : State k} (h₁ : Reach a b)
    (h₂ : Reach b c) : Reach a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hm ih => exact Reach.tail ih hm

/-- The new retirement algorithm's doubling phase is a finite path of actual moves. -/
theorem doubling_phase {k : ℕ} (a : State k) {i j : Fin k} (hij : i≠j)
    (ha : Positive a) (e : ℕ) (he : 2≤e) (hpair : 3*e-2≤a i+a j)
    (hupper : a i≤2*e-2) :
    ∃ b, Reach a b ∧ e≤b i ∧ b i≤2*e-2 ∧ b i+b j=a i+a j ∧
      ∀ t, t≠i → t≠j → b t=a t := by
  have aux : ∀ m : ℕ, ∀ c : State k, Positive c → 3*e-2≤c i+c j →
      c i≤2*e-2 → e-c i=m →
      ∃ b, Reach c b ∧ e≤b i ∧ b i≤2*e-2 ∧ b i+b j=c i+c j ∧
        ∀ t, t≠i → t≠j → b t=c t := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro c hc hcpair hcupper hcm
      by_cases hdone : e≤c i
      · exact ⟨c,Reach.refl c,hdone,hcupper,rfl,fun _ _ _ => rfl⟩
      · have hsmall : c i<e := by omega
        have hlegal := (doubling_loop_legal e (c i) (c j) he hsmall hcpair).1
        have htwice := (doubling_loop_legal e (c i) (c j) he hsmall hcpair).2
        let d := Transfer c i j
        have hmove : Move c d := transfer_move c hij hlegal
        have hd : Positive d := move_positive hc hmove
        have hdi : d i=2*c i := transfer_receipt c i j
        have hdj : d j=c j-c i := transfer_donor c hij
        have hpairsum : d i+d j=c i+c j := by rw [hdi,hdj]; omega
        have hmeasure : e-d i<m := by
          have hpos := hc i
          rw [hdi]
          omega
        rcases ih (e-d i) hmeasure d hd (by omega) (by omega) rfl with
          ⟨b,hreach,hlo,hhi,hsum,hrest⟩
        refine ⟨b,reach_trans (Reach.tail (Reach.refl c) hmove) hreach,
          hlo,hhi,?_,?_⟩
        · omega
        · intro t hti htj
          rw [hrest t hti htj]
          exact transfer_other c hti htj
  exact aux (e-a i) a ha hpair hupper rfl

/-- Semantic form of source Lemma 4.3 with the bank initially holding one token. -/
def BinaryAbsorption (k : ℕ) : Prop :=
  ∀ (a : State k) (p u v : Fin k) (D : ℕ),
    Positive a → p≠u → p≠v → u≠v → a p=1 → 0<D → D<a u → D-1<a v →
    ∃ b, Reach a b ∧ b u=a u-D ∧ (∃ z : ℕ,b p=2^z) ∧
      ∀ t, t≠p → t≠u → t≠v → b t=a t

/-- Absorption retires a specified even target under exactly the reserve bounds used above. -/
theorem retire_after_absorption {k : ℕ} (prior : BinaryAbsorption k)
    (a : State k) (p u v : Fin k) (e : ℕ)
    (ha : Positive a) (hpu : p≠u) (hpv : p≠v) (huv : u≠v)
    (hp : a p=1) (he : 0<e) (hlo : e≤a u) (hreserve : a u-e-1<a v) :
    ∃ b, Reach a b ∧ b u=e ∧ (∃ z : ℕ,b p=2^z) ∧
      ∀ t, t≠p → t≠u → t≠v → b t=a t := by
  by_cases hzero : a u-e=0
  · refine ⟨a,Reach.refl a,?_,⟨0,?_⟩,fun _ _ _ _ => rfl⟩
    · omega
    · simpa using hp
  · have hD : 0<a u-e := by omega
    rcases prior a p u v (a u-e) ha hpu hpv huv hp hD (by omega) hreserve with
      ⟨b,hr,hbu,hpow,hrest⟩
    refine ⟨b,hr,?_,hpow,hrest⟩
    omega

/-- Retire an even target. The helper sum bound is used only if doubling is needed. -/
theorem retire_even_target {k : ℕ} (prior : BinaryAbsorption k)
    (a : State k) (p u v : Fin k) (e : ℕ)
    (ha : Positive a) (hpu : p≠u) (hpv : p≠v) (huv : u≠v)
    (hp : a p=1) (he : 2≤e) (horder : a u≤a v)
    (hpair : a u < e → 3*e-2≤a u+a v) :
    ∃ b, Reach a b ∧ b u=e ∧ (∃ z : ℕ,b p=2^z) ∧
      ∀ t, t≠p → t≠u → t≠v → b t=a t := by
  by_cases hlo : e≤a u
  · exact retire_after_absorption prior a p u v e ha hpu hpv huv hp (by omega)
      hlo ((absorption_reserve_without_loop e (a u) (a v) (by omega) hlo horder).2)
  · have huupper : a u≤2*e-2 := by omega
    rcases doubling_phase a huv ha e he (hpair (by omega)) huupper with
      ⟨c,hr,hlo,hhi,hsum,hrest⟩
    have hc : Positive c := reach_positive ha hr
    have hcp : c p=1 := by rw [hrest p hpu hpv,hp]
    have hcreserve : c u-e-1<c v :=
      (absorption_reserve_after_loop e (c u) (c v) he hlo hhi (by omega)).2
    rcases retire_after_absorption prior c p u v e hc hpu hpv huv hcp
      (by omega) hlo hcreserve with ⟨b,hrb,hbu,hpow,hrestb⟩
    refine ⟨b,reach_trans hr hrb,hbu,hpow,?_⟩
    intro t htp htu htv
    rw [hrestb t htp htu htv,hrest t htu htv]

/-- The remaining-target inequality supplies the pair bound needed by retirement. -/
theorem retire_even_target_from_cover {k : ℕ} (prior : BinaryAbsorption k)
    (a : State k) (p u v : Fin k) (e l s : ℕ)
    (ha : Positive a) (hpu : p≠u) (hpv : p≠v) (huv : u≠v)
    (hp : a p=1) (he : 2≤e) (hl : 3≤l) (horder : a u≤a v)
    (hs : l*e-1≤s) (hcover : a u < e → s≤1+a u+a v+(l-3)*(e-1)) :
    ∃ b, Reach a b ∧ b u=e ∧ (∃ z : ℕ,b p=2^z) ∧
      ∀ t, t≠p → t≠u → t≠v → b t=a t := by
  exact retire_even_target prior a p u v e ha hpu hpv huv hp he horder
    (fun hu => helper_pair_bound l e (a u) (a v) s hl he hs (hcover hu))

end CupSpread

#print axioms CupSpread.Transfer
#print axioms CupSpread.transfer_receipt
#print axioms CupSpread.transfer_donor
#print axioms CupSpread.transfer_other
#print axioms CupSpread.transfer_move
#print axioms CupSpread.reach_trans
#print axioms CupSpread.doubling_phase
#print axioms CupSpread.BinaryAbsorption
#print axioms CupSpread.retire_after_absorption
#print axioms CupSpread.retire_even_target
#print axioms CupSpread.retire_even_target_from_cover
