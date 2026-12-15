import OrderLast
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace OrderCover
open Finset
variable {α : Type*} [DecidableEq α]

/-- Number of final chains when extending a chain with m free positions
by n more letters. -/
def chainCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, m => chainCount n (m+1) + if m = 0 then 0 else chainCount n (m-1)

/-- A chain has fixed prefix b, variable segment z in reverse order, and
remaining suffix t. The two recursive calls split its product with a bit. -/
def splitChains : List α → List α → List α → List α → Finset (List α)
  | [], b, z, t => {b ++ z.reverse ++ t}
  | x :: l, b, z, t =>
      splitChains l b (x :: z) t ∪ match z with
        | [] => ∅
        | y :: zs => splitChains l (x :: b) zs (y :: t)

private theorem split_cons (x : α) (l b z t : List α) :
    splitChains (x :: l) b z t =
      splitChains l b (x :: z) t ∪ (match z with
        | [] => ∅
        | y :: zs => splitChains l (x :: b) zs (y :: t)) := by
  cases z <;> rfl

theorem chain_size (l b z t : List α) :
    (splitChains l b z t).card ≤ chainCount l.length z.length := by
  induction l generalizing b z t with
  | nil => simp [splitChains,chainCount]
  | cons x l ih =>
    rw [split_cons,List.length_cons,chainCount]
    refine (card_union_le _ _).trans (Nat.add_le_add (ih b (x :: z) t) ?_)
    cases z with
    | nil => simp
    | cons y z => simpa using ih (x :: b) z (y :: t)

private theorem chains_aux (l b u v t : List α) (S : Finset α) (sub : S ⊆ l.toFinset) :
    ∃ a ∈ splitChains l b (u ++ v).reverse t, a.Perm (l ++ b ++ u ++ v ++ t) ∧
      ∃ P R : List α, a = P ++ R ∧ P.toFinset = S ∪ (b ++ u).toFinset := by
  induction l generalizing b u v t S with
  | nil =>
    have e : S = ∅ := by simpa using sub
    exact ⟨b ++ u ++ v ++ t, by simp [splitChains], List.Perm.refl _,
      b ++ u,v ++ t,by simp,by simp [e]⟩
  | cons x l ih =>
    have sub' : S.erase x ⊆ l.toFinset := by
      intro a ha
      obtain ⟨hx,h⟩ := mem_erase.mp ha
      simpa [hx] using sub h
    rw [split_cons]
    by_cases hx : x ∈ S
    · induction v using List.reverseRecOn with
      | nil =>
        obtain ⟨a,ha,perm,P,R,e,eq⟩ := ih b (u ++ [x]) [] t (S.erase x) sub'
        refine ⟨a,mem_union_left _ (by simpa using ha),perm.trans ?_,P,R,e,?_⟩
        · simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := l ++ b ++ u) (l₂ := [x])).append_right t
        · rw [eq]
          ext i
          simp
          grind
      | append_singleton v y _ =>
        obtain ⟨a,ha,perm,P,R,e,eq⟩ := ih (x :: b) u v (y :: t) (S.erase x) sub'
        refine ⟨a,mem_union_right _ (by simpa using ha),perm.trans ?_,P,R,e,?_⟩
        · simp [List.append_assoc]
        · rw [eq]
          ext i
          simp
          grind
    · rw [erase_eq_of_notMem hx] at sub'
      obtain ⟨a,ha,perm,P,R,e,eq⟩ := ih b u (v ++ [x]) t S sub'
      refine ⟨a,mem_union_left _ (by simpa using ha),perm.trans ?_,P,R,e,eq⟩
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := l ++ b ++ u ++ v) (l₂ := [x])).append_right t

theorem prefix_chains (l : List α) :
    ∃ C : Finset (List α), C.card ≤ chainCount l.length 0 ∧
      ∀ S ⊆ l.toFinset, ∃ a ∈ C, a.Perm l ∧
        ∃ P R : List α, a = P ++ R ∧ P.toFinset = S := by
  refine ⟨splitChains l [] [] [],chain_size l [] [] [],?_⟩
  intro S sub
  simpa using chains_aux l [] [] [] [] S sub

end OrderCover

#print axioms OrderCover.chainCount
#print axioms OrderCover.splitChains
#print axioms OrderCover.chain_size
#print axioms OrderCover.prefix_chains
