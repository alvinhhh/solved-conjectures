import MallardProducts

namespace Mallard

private theorem rest_add (q : Vec 2) (hq : ∀ i, 1 ≤ q i)
    (i j : Fin 2) (ne : i ≠ j) :
    rest q i + (atom j 1,0) = packet q j := by
  refine Prod.ext ?_ rfl
  funext k
  change (if k = i then 0 else q k - 1) + atom j 1 k = atom j (q j) k
  rcases (show k = i ∨ k = j by omega) with rfl|rfl
  · simp [atom,ne]
  · simp [atom,ne.symm,Nat.sub_add_cancel (hq _)]

/-- When n is two, the edge between pure packets is already a consequence
of the two relations using two copies of the odd generator. -/
theorem redundant (q : Vec 2) (hq : ∀ i, 1 ≤ q i) (c : Fin 2) :
    ¬Minimal (trades q c) := by
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  have ne : i ≠ j := by decide
  let R := fun u v => trades q c u v ∧ (u ≠ packet q i ∨ v ≠ packet q j)
  have e (k : Fin 2) : R (atom k 1,2) (rest q k) := by
    refine ⟨.inr (.inl ⟨k,rfl,rfl⟩),.inl ?_⟩
    intro h
    have e : (2:ℕ) = 0 := congrArg Prod.snd h
    omega
  have a := Path.move (atom i 1,0) (e j)
  have b := Path.move (atom j 1,0) (e i)
  rw [rest_add q hq j i ne.symm] at a
  rw [rest_add q hq i j ne] at b
  have hit : ((atom j 1,2) : V 2) + (atom i 1,0) = (atom i 1,2)+(atom j 1,0) :=
    Prod.ext (add_comm (atom j 1) (atom i 1)) rfl
  rw [hit] at a
  intro hm
  exact hm _ _ (.inr (.inr ⟨i,j,rfl,rfl,rfl⟩)) (a.symm.trans b)

/-- The presentation for the complementary products, with the boundary
case separated. The conclusion includes generation of the whole congruence. -/
theorem remark_six {n : ℕ} (q : Vec n) (hn : 2 ≤ n) (hl : ∀ i, 3 ≤ q i)
    (ho : ∀ i, q i % 2 = 1) (hc : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j))
    (c : Fin n) :
    (Presents (complement q) (extra q) (trades q c) ∧ Minimal (trades q c)) ↔
      3 ≤ n := by
  constructor
  · rintro ⟨_,hm⟩
    by_contra! lt
    have : n = 2 := by omega
    subst n
    exact redundant q (fun i => (show 1 ≤ 3 by decide).trans (hl i)) c hm
  · intro h
    exact mallard q h hl ho hc c

end Mallard
