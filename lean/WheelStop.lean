import WheelLive

/-! Stop at the first nonincrease in complexity, or at a unit increase
supporting a pair whose periods fit side by side. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


def Halt (w : ℕ → α) (n : ℕ) (S : Finset (Template α)) (j : ℕ) :=
  (Fac w n (j+1)).card ≤ (Fac w n j).card ∨
    ∃ u v, Pair w n S j u v ∧ u.1.1+v.1.1 ≤ j

structure Prefix (w : ℕ → α) (n : ℕ) (S : Finset (Template α)) (H : ℕ) : Prop where
  family : Family w n S
  bound : H ≤ n
  before : ∀ j < H, ¬ Halt w n S j

theorem Family.stop (h : Family w n S) :
    ∃ H, Prefix w n S H ∧ Halt w n S H := by
  have hn : Halt w n S n := by left; simp [Fac]
  have ex : ∃ j, Halt w n S j := ⟨n,hn⟩
  exact ⟨Nat.find ex,⟨h,Nat.find_min' ex hn,fun _ => Nat.find_min ex⟩,Nat.find_spec ex⟩

theorem Prefix.rise (g : Prefix w n S H) (hj : j < H) :
    (Fac w n j).card < (Fac w n (j+1)).card :=
  Nat.lt_of_not_ge (fun h => g.before j hj (Or.inl h))

theorem Prefix.growth (g : Prefix w n S H) (hj : j < H) : 1 ≤ slope w n j := by
  have hr : ((Fac w n j).card : ℝ) + 1 ≤ (Fac w n (j+1)).card := by
    exact_mod_cast Nat.succ_le_of_lt (g.rise hj)
  rw [slope]
  linarith only [hr]

theorem Prefix.below (g : Prefix w n S H) (hj : j < H) (a : Pair w n S j u v) :
    j < u.1.1+v.1.1 :=
  Nat.lt_of_not_ge (fun h => g.before _ hj (Or.inr ⟨u,v,a,h⟩))

theorem multiple
    (two : 2 ≤ (live S j).card) (lt : slope w n j < 2) :
    ∃ u v, Pair w n S j u v := by
  have a : (Fac w n (j+1)).card ≤ (Fac w n j).card + 1 := by
    have b : ((Fac w n (j+1)).card : ℝ) < (Fac w n j).card + 2 := by
      rw [slope] at lt
      linarith only [lt]
    have c : (Fac w n (j+1)).card < (Fac w n j).card + 2 := by exact_mod_cast b
    omega
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp two
  rcases le_total v.1.1 u.1.1 with h|h
  · exact ⟨u,v,a,hu,hv,ne,h⟩
  · exact ⟨v,u,a,hv,hu,ne.symm,h⟩

theorem Prefix.tail (g : Prefix w n S H) (ha : A + (Fac w n H).card = n+1) :
    H ≤ A ∧ ∀ j ∈ Icc H (n+1), isum j (n+1) (active (entries S)) ≤ ((A-j : ℕ) : ℝ) := by
  obtain ⟨a,_,_,b⟩ := profile w n H A (Fac w n H).card (entries S) g.bound ha rfl
    (fun _ hj => g.growth (mem_Ico.mp hj).2) g.family.rank_bill g.family.vanish
  exact ⟨a,b⟩

end RationalPower.Wheels

#print axioms RationalPower.Wheels.Halt
#print axioms RationalPower.Wheels.Prefix
#print axioms RationalPower.Wheels.Family.stop
#print axioms RationalPower.Wheels.Prefix.rise
#print axioms RationalPower.Wheels.Prefix.growth
#print axioms RationalPower.Wheels.Prefix.below
#print axioms RationalPower.Wheels.multiple
#print axioms RationalPower.Wheels.Prefix.tail
