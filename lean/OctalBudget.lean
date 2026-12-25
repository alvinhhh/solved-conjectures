import OctalInduction
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Ring.Int

namespace HeapBudget
variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

def indicates (z : ℤ) (x : G) : Prop :=
  (z < 0 → x < 0) ∧ (z = 0 → x = 0) ∧ (0 < z → 0 < x)

/-- Lists represent arbitrary finite positions including repetitions.
The total weight and total game value are invariant under permutation. -/
def Budget (A : ℕ → G) (S : ℕ → Prop) (f : ℕ → ℤ) : Prop :=
  ∀ l : List ℕ, (∀ h ∈ l, S h) → indicates (l.map f).sum (l.map A).sum

def Mixed (S : ℕ → Prop) (f : ℕ → ℤ) : Prop :=
  (∃ a, S a ∧ 0 < f a) ∧ ∃ b, S b ∧ f b < 0

def shape (S : ℕ → Prop) : Prop :=
  S 6 ∧ (S 18 ∨ S 24) ∧ (∀ h, S h → h = 6 ∨ h = 12 ∨ h = 18 ∨ h = 24)

def weight (h : ℕ) : ℤ :=
  if h = 6 then -1 else if h = 18 then 1 else if h = 24 then 2 else 0

private theorem signs {u : G} (hu : 0 < u) (z : ℤ) : indicates z (z • u) := by
  refine ⟨fun hn => ?_, by rintro rfl; simp, zsmul_pos hu⟩
  have := zsmul_pos hu (neg_pos.mpr hn)
  rwa [neg_smul,neg_pos] at this

variable {A : ℕ → G} {up : G} {S : ℕ → Prop} {f : ℕ → ℤ}
namespace HeapFacts

theorem shape_budget (F : HeapFacts A up) (hs : shape S) :
    Budget A S weight ∧ Mixed S weight := by
  constructor
  · have hw : ∀ h, S h → A h = weight h • (-A 6) := by
      intro h hh
      rcases hs.2.2 h hh with rfl|rfl|rfl|rfl
      · simp [weight]
      · simp [weight,F.eqTwelve]
      · simpa [weight] using eq_neg_of_add_eq_zero_left F.eqEighteen
      · simpa [weight, smul_neg, two_smul] using eq_neg_of_add_eq_zero_left F.eqTwentyFour
    intro l hl
    have tot : (l.map A).sum = (l.map weight).sum • (-A 6) := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_smul,
          hw a (hl a (by simp)),ih (fun h hh => hl h (List.mem_cons_of_mem _ hh))]
    rw [tot]
    exact signs (neg_pos.mpr F.negSix) _
  · refine ⟨?_,6,hs.1,by decide⟩
    rcases hs.2.1 with h|h
    · exact ⟨18,h,by decide⟩
    · exact ⟨24,h,by decide⟩

omit [IsOrderedAddMonoid G] in
private theorem singleton (b : Budget A S f) {h : ℕ} (hs : S h) :
    indicates (f h) (A h) := by
  simpa using b [h] (by simpa)

/-- A positive heap paired against sufficiently many sixes must be small.
The proof only needs a negative budget total on this one test. -/
theorem member_pos (F : HeapFacts A up) (b : Budget A S f)
    (h6 : S 6) (hn : f 6 < 0) {h : ℕ} (hh : 1 ≤ h) (hs : S h) (hp : 0 < f h) :
    h = 18 ∨ h = 24 := by
  let n := (f h + f h + 1).toNat
  have many : (↑n : ℤ) * f 6 ≤ -↑n := by
    have z := mul_le_mul_of_nonneg_left (show f 6 ≤ -1 by omega) (Int.natCast_nonneg n)
    simpa using z
  have small : f h + (f h + n • f 6) < 0 := by
    rw [nsmul_eq_mul]
    dsimp [n] at *
    omega
  have hi := b (h::h::List.replicate n 6) (by
    intro i hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl|rfl|hh'
    · exact hs
    · exact hs
    · have := (List.mem_replicate.mp hh').2
      rwa [this])
  simp only [List.map_cons,List.sum_cons,List.map_replicate,List.sum_replicate] at hi
  apply F.small hh ((singleton b hs).2.2 hp)
  have z := hi.1 small
  rw [←add_assoc] at z
  exact le_of_add_le_add_right (z.le.trans (F.bound n))

theorem supports (F : HeapFacts A up) (hS : ∀ h, S h → 1 ≤ h) :
    (∃ f, Budget A S f ∧ Mixed S f) ↔ shape S := by
  refine ⟨?_,fun hs => ⟨weight,F.shape_budget hs⟩⟩
  rintro ⟨f,b,⟨a,ha,pa⟩,c,hc,nc⟩
  obtain rfl : c = 6 := (F.negative (hS _ hc)).mp ((singleton b hc).1 nc)
  refine ⟨hc,?_,?_⟩
  · rcases F.member_pos b hc nc (hS _ ha) ha pa with rfl|rfl
    · exact Or.inl ha
    · exact Or.inr ha
  intro h hs
  rcases lt_trichotomy (f h) 0 with hn|hz|hp
  · exact Or.inl ((F.negative (hS _ hs)).mp ((singleton b hs).1 hn))
  · exact Or.inr (Or.inl ((F.zero_iff (hS _ hs)).mp ((singleton b hs).2.1 hz)))
  · exact Or.inr (Or.inr (F.member_pos b hc nc (hS _ hs) hs hp))

end HeapFacts
end HeapBudget

#print axioms HeapBudget.indicates
#print axioms HeapBudget.Budget
#print axioms HeapBudget.Mixed
#print axioms HeapBudget.shape
#print axioms HeapBudget.weight
#print axioms HeapBudget.HeapFacts.shape_budget
#print axioms HeapBudget.HeapFacts.member_pos
#print axioms HeapBudget.HeapFacts.supports
