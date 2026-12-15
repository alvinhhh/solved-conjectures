import MallardUnique

namespace Mallard
open Finset
variable {n : ℕ} {q s : Vec n} {P F : ℕ}

private theorem remove_atom (u : Vec n) (i : Fin n) (m : ℕ) (le : m ≤ u i) :
    ∃ v : Vec n, u = atom i m + v := by
  refine ⟨fun j => u j - atom i m j,?_⟩
  funext j
  simp only [Pi.add_apply,atom]
  by_cases h : j = i
  · subst j;simp [Nat.add_sub_of_le le]
  · simp [h]

private theorem minimizer (R : V n → V n → Prop) (x : V n) (w : Vec n) :
    ∃ y, Path R x y ∧ (∀ z, Path R x z → y.2 ≤ z.2) ∧
      ∀ z, Path R x z → z.2 = y.2 → old w y.1 ≤ old w z.1 := by
  classical
  let A := fun k => ∃ y, Path R x y ∧ y.2 = k
  have a : ∃ k, A k := ⟨_,x,.refl x,rfl⟩
  obtain ⟨y,h,e⟩ := Nat.find_spec a
  let B := fun k => ∃ z, Path R x z ∧ z.2 = Nat.find a ∧ old w z.1 = k
  have b : ∃ k, B k := ⟨_,y,h,e,rfl⟩
  obtain ⟨z,g,f,j⟩ := Nat.find_spec b
  refine ⟨z,g,fun u hu => ?_,fun u hu t => ?_⟩
  · rw [f];exact Nat.find_min' a ⟨u,hu,rfl⟩
  · rw [j];exact Nat.find_min' b ⟨u,hu,t.trans f,rfl⟩

theorem reduce (a : Base q s P F) (c : Fin n) (x : V n) :
    ∃ y, Path (trades q c) x y ∧ Normal q y := by
  let w : Vec n := fun i => i.val * s i
  obtain ⟨⟨u,k⟩,h,small,light⟩ := minimizer (trades q c) x w
  refine ⟨(u,k),h,?_,?_,?_⟩
  · change k ≤ 3
    by_contra! gt
    have ht : trades q c (0,4) (four q c) := .inl ⟨rfl,rfl⟩
    have r := Path.move (u,k-4) ht
    have e : ((0,4) : V n) + (u,k-4) = (u,k) := Prod.ext (zero_add _) (show 4+(k-4)=k by omega)
    rw [e] at r
    have hh : k ≤ 0 + (k-4) := small _ (h.trans r)
    omega
  · change 2 ≤ k → u = 0
    intro ge
    funext i
    change u i = 0
    by_contra! ne
    obtain ⟨v,e⟩ := remove_atom u i 1 (by omega)
    have ht : trades q c (atom i 1,2) (rest q i) := .inr (.inl ⟨i,rfl,rfl⟩)
    have r := Path.move (v,k-2) ht
    have eq : ((atom i 1,2) : V n)+(v,k-2) = (u,k) :=
      Prod.ext e.symm (show 2+(k-2)=k by omega)
    rw [eq] at r
    have hh : k ≤ 0 + (k-2) := small _ (h.trans r)
    omega
  · intro i hi
    change u i < q i
    by_contra! ge
    let j : Fin n := ⟨i.val-1,by omega⟩
    have hj : j.val+1 = i.val := by unfold j;simp only;omega
    obtain ⟨v,e⟩ := remove_atom u i (q i) ge
    have ht : trades q c (packet q j) (packet q i) := .inr (.inr ⟨j,i,hj,rfl,rfl⟩)
    have r := Path.move (v,k) ht
    have eq : packet q i + (v,k) = (u,k) := Prod.ext e.symm (Nat.zero_add k)
    rw [eq] at r
    have hh : old w u ≤ old w (atom j (q j) + v) := light _ (h.trans r.symm) (Nat.zero_add k)
    have he := a.2.2.2.1
    have hp : 0 < P := by rw [← he i];exact Nat.mul_pos (a.2.2.1 i) (lt_of_lt_of_le (by decide) (a.2.1 i))
    rw [e,old_add,old_add,old_atom,old_atom] at hh
    simp only [w,mul_assoc,he] at hh
    have := Nat.mul_lt_mul_of_pos_right (show j.val < i.val by omega) hp
    omega

theorem presents (a : Base q s P F) (c : Fin n) : Presents s F (trades q c) := by
  intro x y
  refine ⟨conserved a c,fun e => ?_⟩
  obtain ⟨u,h,hu⟩ := reduce a c x
  obtain ⟨v,g,hv⟩ := reduce a c y
  have eq := unique a hu hv ((conserved a c h).symm.trans (e.trans (conserved a c g)))
  rw [eq] at h
  exact h.trans g.symm

end Mallard
