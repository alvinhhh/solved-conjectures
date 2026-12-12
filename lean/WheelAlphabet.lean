import PowerCover
import Mathlib.Data.Nat.Find

/-! Recoding with a left inverse preserves distinctness on all factors.
Natural-number alphabets suffice for the unrestricted extremum. -/
noncomputable section
namespace RationalPower.Wheels
open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem read_block (w : ℕ → α) (f : α → β) (i k : ℕ) :
    (block w i k).map f = block (f ∘ w) i k := by
  simp [block,Function.comp_def]

theorem relabel (w : ℕ → α) (f : α → β) (g : β → α) (back : ∀ i, g (f (w i)) = w i)
    (n : ℕ) :
    rp w n ≤ rp (f ∘ w) n ∧ (Fac w n 1).card ≤ (Fac (f ∘ w) n 1).card := by
  have inv (i l : ℕ) : ((block w i l).map f).map g = block w i l := by
    rw [read_block,read_block,show g ∘ (f ∘ w) = w from funext back]
  have dec (u : List α) (hu : u ∈ factors w n) : (u.map f).map g = u := by
    obtain ⟨i,_,h⟩ := (mem_factors _ _ _).mp hu
    exact (congrArg (fun x : List α => (x.map f).map g) h.symm).trans ((inv _ _).trans h)
  constructor
  · apply card_le_card_of_injOn (List.map f)
    · intro u hu
      obtain ⟨h,p,hp,hp',len,hper⟩ := (mem_below _ _ _ _).mp hu
      obtain ⟨i,hi,hb⟩ := (mem_factors _ _ _).mp h
      rw [← hb,read_block]
      apply (mem_below _ _ _ _).mpr
      refine ⟨(mem_factors _ _ _).mpr ⟨i,by simpa only [block_length] using hi,by rw [block_length]⟩,
        p,hp,hp',by rwa [block_length],?_⟩
      have old := (period_block w i u.length p).mp (by rw [hb]; exact hper)
      exact (period_block _ _ _ _).mpr fun k hk => congrArg f (old k hk)
    · intro u hu v hv h
      exact (dec u ((mem_below _ _ _ _).mp hu).1).symm.trans
        ((congrArg (List.map g) h).trans (dec v ((mem_below _ _ _ _).mp hv).1))
  · apply card_le_card_of_injOn (List.map f)
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := (mem_fac _ _ _ _).mp hu
      exact (mem_fac _ _ _ _).mpr ⟨i,hi,(read_block w f i 1).symm⟩
    · intro u hu v hv h
      obtain ⟨i,_,rfl⟩ := (mem_fac _ _ _ _).mp hu
      obtain ⟨k,_,rfl⟩ := (mem_fac _ _ _ _).mp hv
      exact (inv i 1).symm.trans ((congrArg (List.map g) h).trans (inv k 1))

theorem recode (w : ℕ → α) (n : ℕ) :
    ∃ v : ℕ → ℕ, rp w n ≤ rp v n ∧ (Fac w n 1).card ≤ (Fac v n 1).card := by
  classical
  let f := fun a => if h : ∃ i, w i = a then Nat.find h else 0
  have inv (i : ℕ) : w (f (w i)) = w i := by
    have e : ∃ k, w k = w i := ⟨i,rfl⟩
    simp only [f,dite_eq_left e,Nat.find_spec e]
  exact ⟨f ∘ w,relabel w f w inv n⟩

theorem count_bound (w : ℕ → α) (n : ℕ) : rp w n ≤ (n+1)*(n+1) := by
  have sub : below w n (n+1) ⊆ factors w n := fun _ h => ((mem_below _ _ _ _).mp h).1
  calc
    _ ≤ (factors w n).card := card_le_card sub
    _ ≤ ∑ j ∈ range (n+1), (Fac w n j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range (n+1), (n+1) := by
      apply sum_le_sum
      intro j _
      unfold Fac
      exact (card_image_le.trans_eq (card_range _)).trans (Nat.sub_le _ _)
    _ = _ := by simp

def extremum (α : Type*) [DecidableEq α] (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ w : ℕ → α, rp w n = k) ((n+1)*(n+1))

theorem maximum (α : Type*) [DecidableEq α] [Nonempty α] (n : ℕ) :
    (∃ w : ℕ → α, rp w n = extremum α n) ∧ (∀ w : ℕ → α, rp w n ≤ extremum α n) := by
  classical
  let w : ℕ → α := fun _ => Classical.arbitrary α
  unfold extremum
  exact ⟨Nat.findGreatest_spec (P:=fun k => ∃ t : ℕ → α, rp t n = k) (count_bound w n) ⟨w,rfl⟩,
    fun v => Nat.le_findGreatest (P:=fun k => ∃ t : ℕ → α, rp t n = k) (count_bound v n) ⟨v,rfl⟩⟩

theorem maximum_chain (α : Type*) [DecidableEq α] [Nontrivial α] (n : ℕ) :
    extremum Bool n ≤ extremum α n ∧ extremum α n ≤ extremum ℕ n := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne α
  let f := fun t : Bool => if t then a else b
  let g := fun x : α => decide (x = a)
  have inv : ∀ i, g (f i) = i := by
    intro i
    cases i <;> simp [g,f,ne.symm]
  obtain ⟨w,hw⟩ := (maximum Bool n).1
  obtain ⟨v,hv⟩ := (maximum α n).1
  obtain ⟨z,hz,_⟩ := recode v n
  exact ⟨hw.ge.trans ((relabel w f g (fun i => inv (w i)) n).1.trans ((maximum α n).2 _)),
    hv.ge.trans (hz.trans ((maximum ℕ n).2 z))⟩

end RationalPower.Wheels

#print axioms RationalPower.Wheels.read_block
#print axioms RationalPower.Wheels.relabel
#print axioms RationalPower.Wheels.recode
#print axioms RationalPower.Wheels.count_bound
#print axioms RationalPower.Wheels.extremum
#print axioms RationalPower.Wheels.maximum
#print axioms RationalPower.Wheels.maximum_chain
