import NestedCopies
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A local descent witness controls finite metric ball sizes without choosing geodesics. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


structure Steps (d : Metric X) (L : ℕ) (w : X → Finset X) : Prop where
  mem : ∀ x, x ∈ w x
  down : ∀ x y, 0 < d.d x y → d.d x y < L → ∃ z ∈ w x, d.d z y < d.d x y

variable {d f : Metric X} {e : Metric I} {a : I → X} {w : X → Finset X}

def extend (w : X → Finset X) (A : Finset X) (x : X) :=
  if x ∈ A then w x ∪ A else w x

theorem Steps.grow (h : Steps d L w) (p : Join d f e a) {A : Finset X}
    (allmem : ∀ i, a i ∈ A) : Steps f L (extend w A) := by
  have sub (x : X) : w x ⊆ extend w A x := by
    unfold extend
    split
    · exact subset_union_left
    exact Subset.refl _
  refine ⟨fun x => sub x (h.mem x),?_⟩
  intro x y pos sm
  by_cases g : f.d x y = d.d x y
  · rw [g] at pos sm ⊢
    obtain ⟨z,hz,t⟩ := h.down _ _ pos sm
    exact ⟨z,sub _ hz,(p.old _ _).trans_lt t⟩
  obtain ⟨i,j,n,eq⟩ := p.via x y g
  by_cases hi : x = a i
  · subst x
    rw [extend,ite_eq_left (allmem i)]
    exact ⟨a j,mem_union_right _ (allmem j),by have := p.old (a j) y; have := e.pos n; omega⟩
  obtain ⟨z,hz,t⟩ := h.down _ _ (d.pos hi) (by omega)
  exact ⟨z,sub _ hz,by have := p.path z y i j; omega⟩

variable [Fintype X]

def ball (d : Metric X) (x : X) (t : ℕ) := univ.filter (fun y => d.d x y ≤ t)

theorem ball_mem {x y : X} : y ∈ ball d x t ↔ d.d x y ≤ t := by simp [ball]

theorem Steps.volume (h : Steps d L w) (deg : ∀ x, (w x).card ≤ m)
    (x : X) (small : t < L) : (ball d x t).card ≤ m^t := by
  induction t generalizing x with
  | zero =>
    rw [pow_zero]
    have sub : ball d x 0 ⊆ {x} := by
      intro y hy
      exact mem_singleton.mpr (Classical.byContradiction
        (fun n => (d.pos (Ne.symm n)).not_ge (ball_mem.mp hy)))
    exact (card_le_card sub).trans (by simp)
  | succ t ih =>
    have sub : ball d x (t+1) ⊆ (w x).biUnion (fun z => ball d z t) := by
      intro y hy
      have close := ball_mem.mp hy
      apply mem_biUnion.mpr
      by_cases xy : x = y
      · exact ⟨x,h.mem _,ball_mem.mpr (by rw [xy,d.self]; exact Nat.zero_le _)⟩
      obtain ⟨z,hz,n⟩ := h.down _ _ (d.pos xy) (close.trans_lt small)
      exact ⟨z,hz,ball_mem.mpr (by omega)⟩
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ ∑ z ∈ w x, (ball d z t).card := card_biUnion_le
      _ ≤ ∑ _ ∈ w x, m^t := sum_le_sum (fun z _ => ih z (by omega))
      _ = (w x).card * m^t := by simp
      _ ≤ m^(t+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (deg x)

theorem Steps.forbidden (h : Steps d L w) (deg : ∀ x, (w x).card ≤ m)
    (pos : 0 < L) (hm : 0 < m) (A : Finset X) :
    (A.biUnion (fun x => ball d x (L-1))).card ≤ A.card * m^L := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ A, m^L := sum_le_sum (fun x _ =>
      (h.volume deg x (by omega : L-1 < L)).trans (Nat.pow_le_pow_right hm (by omega)))
    _ = _ := by simp

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.Steps
#print axioms ReplacementPF.Nested.extend
#print axioms ReplacementPF.Nested.Steps.grow
#print axioms ReplacementPF.Nested.ball
#print axioms ReplacementPF.Nested.ball_mem
#print axioms ReplacementPF.Nested.Steps.volume
#print axioms ReplacementPF.Nested.Steps.forbidden
