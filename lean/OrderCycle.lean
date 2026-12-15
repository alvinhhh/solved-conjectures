import OrderThreshold
import Mathlib.Data.Fintype.Card

namespace DigraphOrder
open Finset
variable {n m s : ℕ}

def step (hn : 0 < n) (x : Fin n) : Fin n :=
  if h : x.val + 1 < n then ⟨x.val + 1, h⟩ else ⟨0, hn⟩

private theorem step_val (hn : 0 < n) (x : Fin n) :
    (step hn x).val = x.val + 1 ∨ x.val + 1 = n ∧ (step hn x).val = 0 := by
  unfold step
  split <;> simp
  omega

theorem full_cycle (hn : 0 < n) {X : Finset (Fin n)} (ne : X.Nonempty)
    (cl : ∀ x ∈ X, step hn x ∈ X) : X = univ := by
  have tozero : ∀ k : ℕ, ∀ x ∈ X, n ≤ x.val + k → (⟨0, hn⟩ : Fin n) ∈ X := by
    intro k
    induction k with
    | zero => intro x hx e; omega
    | succ k ih =>
      intro x hx e
      have h := cl x hx
      rcases step_val hn x with hs | ⟨_,hs⟩
      · exact ih _ h (by omega)
      rwa [show step hn x = ⟨0,hn⟩ from Fin.ext hs] at h
  obtain ⟨x,hx⟩ := ne
  have allmem : ∀ i (h : i < n), (⟨i,h⟩ : Fin n) ∈ X := by
    intro i
    induction i with
    | zero => intro h; exact tozero n x hx (by omega)
    | succ i ih =>
      intro h
      have next := cl _ (ih (by omega))
      simpa [step,h] using next
  exact eq_univ_of_forall fun y => allmem y.val y.isLt

theorem first_threshold (pos : 0 < m) (size : m ≤ n) (hs : 1 ≤ s) :
    forces (univ : Finset (Fin n)) m s 1 ↔ small (univ : Finset (Fin n)) m s := by
  have sn : m ≤ (univ : Finset (Fin n)).card := by simpa using size
  by_cases h : 2 ≤ s
  · exact threshold pos sn h
  have es : s = 1 := by omega
  subst s
  refine ⟨short_necessary pos, ?_⟩
  intro bound D g
  suffices m = n from ⟨univ,Subset.rfl, by simp [this],g.2⟩
  by_contra e
  have hn : 0 < n := by omega
  let R := fun x y => y = step hn x
  have gr : graph R univ 1 := by
    constructor
    · intro x _
      have hv := step_val hn x
      change x ≠ step hn x
      omega
    exact degree_one.mpr fun x _ => ⟨_,mem_univ _,rfl⟩
  obtain ⟨X,_,ne,lx,sz⟩ := bound R gr
  have all := full_cycle hn ne (by
    intro x hx
    obtain ⟨y,hy,eq⟩ := lx x hx
    exact (show y = step hn x from eq) ▸ hy)
  rw [all] at sz
  simp at sz
  omega

def cyclicTwo (hn : 0 < n) (x y : Fin n) :=
  y = step hn x ∨ y = step hn (step hn x)

theorem cyclic_graph (hn : 3 ≤ n) : graph (cyclicTwo (by omega : 0 < n)) univ 2 := by
  have hp : 0 < n := by omega
  constructor
  · intro x _
    have a := step_val hp x
    have b := step_val hp (step hp x)
    unfold cyclicTwo
    omega
  intro x _
  have b := step_val hp (step hp x)
  have ne : step hp x ≠ step hp (step hp x) := by omega
  refine ⟨{step hp x, step hp (step hp x)},subset_univ _,by simp [ne],?_⟩
  intro y hy
  simpa [cyclicTwo] using hy

theorem cyclic_lower (hn : 0 < n) {X : Finset (Fin n)} (ne : X.Nonempty)
    (h : live (cyclicTwo hn) X) : n ≤ 2 * X.card := by
  have all : X ∪ X.image (step hn) = univ := by
    apply full_cycle hn (ne.mono subset_union_left)
    intro y hy
    rcases mem_union.mp hy with hmem | hmem
    · exact mem_union_right _ (mem_image_of_mem _ hmem)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
    obtain ⟨z,hz,ez⟩ := h x hx
    rcases ez with rfl | rfl
    · exact mem_union_right _ (mem_image_of_mem _ hz)
    exact mem_union_left _ hz
  have c := card_union_le X (X.image (step hn))
  rw [all] at c
  have ci : (X.image (step hn)).card ≤ X.card := card_image_le
  simp only [card_univ,Fintype.card_fin] at c
  omega

theorem cyclic_full (hn : 0 < n) {X : Finset (Fin n)} (ne : X.Nonempty)
    (h : two (cyclicTwo hn) X) : X = univ := by
  apply full_cycle hn ne
  intro x hx
  obtain ⟨a,ha,b,hb,nab,ea,eb⟩ := h x hx
  rcases ea with rfl | rfl
  · exact ha
  rcases eb with rfl | rfl
  · exact hb
  exact (nab rfl).elim

end DigraphOrder

#print axioms DigraphOrder.step
#print axioms DigraphOrder.full_cycle
#print axioms DigraphOrder.first_threshold
#print axioms DigraphOrder.cyclicTwo
#print axioms DigraphOrder.cyclic_graph
#print axioms DigraphOrder.cyclic_lower
#print axioms DigraphOrder.cyclic_full
