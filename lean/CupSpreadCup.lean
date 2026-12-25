import CupSpreadConstructive
import CupSpreadDomain

namespace CupSpread
open scoped BigOperators

/-- Source Lemma4.5, specialized to the even measuring cup of size two. -/
def CupTwo (k : ℕ) : Prop :=
  ∀ (a : State k) (z p f : Fin k), Positive a → z≠p → z≠f → p≠f →
    a z=2 → a p%2=1 → 2<a f →
    ∃ b, Reach a b ∧ b z=2 ∧ b p=a p+2 ∧ b f=a f-2 ∧
      ∀ t, t≠z → t≠p → t≠f → b t=a t

theorem total_upper_except {k : ℕ} (a : State k) (p : Fin k) (c : ℕ)
    (hcap : ∀i,i≠p → a i≤c) : Total a≤a p+(k-1)*c := by
  have hsum := Finset.sum_le_sum (s := Finset.univ.erase p) (f := a)
    (g := fun _ : Fin k => c) (fun i hi => hcap i (Finset.mem_erase.mp hi).1)
  have hsum' : (∑ i ∈ Finset.univ.erase p,a i)≤(k-1)*c := by
    simpa [Nat.mul_comm] using hsum
  have heq := Finset.sum_erase_add (s := Finset.univ) a (Finset.mem_univ p)
  dsimp only [Total]
  omega

theorem odd_target_donor {k : ℕ} (a : State k) (z p : Fin k) (u : ℕ)
    (hk : 3≤k) (hu : 3≤u) (hz : a z=2) (hp : a p<u)
    (hN : 2*u+2*(k-2)≤Total a) :
    ∃ f, f≠z ∧ f≠p ∧ 2<a f := by
  classical
  by_contra hn
  have hcap : ∀i,i≠p → a i≤2 := by
    intro i hip
    by_cases hiz : i=z
    · subst i
      omega
    · by_contra hsmall
      exact hn ⟨i,hiz,hip,by omega⟩
  have hbound := total_upper_except a p 2 hcap
  have hbad : Total a<u+2*(k-1) := by omega
  exact cup_donor_contradiction (Total a) k u hk hu hN hbad

/-- Repeated legal cup uses lower an odd field to an odd target. -/
theorem cup_lower_odd {k : ℕ} (prior : CupTwo k)
    (a : State k) (z p y : Fin k) (u : ℕ)
    (ha : Positive a) (hzp : z≠p) (hzy : z≠y) (hpy : p≠y)
    (hz : a z=2) (hp : a p%2=1) (hy : a y%2=1)
    (hu : 0<u) (huodd : u%2=1) (hlo : u≤a p) :
    ∃ b, Reach a b ∧ b p=u ∧ b z=2 := by
  have aux : ∀ m : ℕ, ∀ c : State k, Positive c → c z=2 → c p%2=1 → c y%2=1 →
      u≤c p → c p-u=m → ∃ b, Reach c b ∧ b p=u ∧ b z=2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro c hc hcz hcp hcy hclo hcm
      by_cases heq : c p=u
      · exact ⟨c,Reach.refl c,heq,hcz⟩
      · have hlarge : 2<c p := by omega
        rcases prior c z y p hc hzy hzp (Ne.symm hpy) hcz hcy hlarge with
          ⟨d,hr,hdz,hdy,hdp,_⟩
        have hd : Positive d := reach_positive hc hr
        have hdpo : d p%2=1 := by omega
        have hdyo : d y%2=1 := by omega
        have hdlo : u≤d p := by omega
        have hm : d p-u<m := by omega
        rcases ih (d p-u) hm d hd hdz hdpo hdyo hdlo rfl with ⟨b,hrb,hbp,hbz⟩
        exact ⟨b,reach_trans hr hrb,hbp,hbz⟩
  exact aux (a p-u) a ha hz hp hy hlo rfl

/-- Repeated legal cup uses raise an odd field, with donor existence proved from total count. -/
theorem cup_raise_odd {k : ℕ} (prior : CupTwo k)
    (a : State k) (z p : Fin k) (u : ℕ)
    (ha : Positive a) (hzp : z≠p) (hk : 3≤k) (hz : a z=2) (hp : a p%2=1)
    (hu : 3≤u) (huodd : u%2=1) (hhi : a p≤u)
    (hN : 2*u+2*(k-2)≤Total a) :
    ∃ b, Reach a b ∧ b p=u ∧ b z=2 := by
  have aux : ∀ m : ℕ, ∀ c : State k, Positive c → c z=2 → c p%2=1 →
      c p≤u → 2*u+2*(k-2)≤Total c → u-c p=m →
      ∃ b, Reach c b ∧ b p=u ∧ b z=2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro c hc hcz hcp hchi hcN hcm
      by_cases heq : c p=u
      · exact ⟨c,Reach.refl c,heq,hcz⟩
      · have hsmall : c p<u := by omega
        rcases odd_target_donor c z p u hk hu hcz hsmall hcN with ⟨f,hfz,hfp,hflarge⟩
        rcases prior c z p f hc hzp (Ne.symm hfz) (Ne.symm hfp) hcz hcp hflarge with
          ⟨d,hr,hdz,hdp,_,_⟩
        have hd : Positive d := reach_positive hc hr
        have hdo : d p%2=1 := by omega
        have hdhi : d p≤u := by omega
        have hdN : 2*u+2*(k-2)≤Total d := by
          rw [original_reach_total (reach_is_original hc hr)]
          exact hcN
        have hm : u-d p<m := by omega
        rcases ih (u-d p) hm d hd hdz hdo hdhi hdN rfl with ⟨b,hrb,hbp,hbz⟩
        exact ⟨b,reach_trans hr hrb,hbp,hbz⟩
  exact aux (u-a p) a ha hz hp hhi hN rfl

/-- The new two-odd-target lemma's entire odd-coordinate adjustment is an actual finite path. -/
theorem cup_fix_odd {k : ℕ} (prior : CupTwo k)
    (a : State k) (z p y : Fin k) (u : ℕ)
    (ha : Positive a) (hzp : z≠p) (hzy : z≠y) (hpy : p≠y) (hk : 3≤k)
    (hz : a z=2) (hp : a p%2=1) (hy : a y%2=1)
    (hu : 0<u) (huodd : u%2=1) (hN : 2*u+2*(k-2)≤Total a) :
    ∃ b, Reach a b ∧ b p=u ∧ b z=2 := by
  by_cases hlo : u≤a p
  · exact cup_lower_odd prior a z p y u ha hzp hzy hpy hz hp hy hu huodd hlo
  · have hupos : 3≤u := by have := ha p; omega
    exact cup_raise_odd prior a z p u ha hzp hk hz hp hupos huodd (by omega) hN

end CupSpread

#print axioms CupSpread.CupTwo
#print axioms CupSpread.total_upper_except
#print axioms CupSpread.odd_target_donor
#print axioms CupSpread.cup_lower_odd
#print axioms CupSpread.cup_raise_odd
#print axioms CupSpread.cup_fix_odd
