import WordAssembly
import WordFinish

namespace WordsLower

theorem tag_equal {K j k b c x y : ℕ} (hk : 0 < K) (a : keys K j b) (a' : keys K k c)
    (hx : x < 2*K) (hy : y < 2*K) (e : b+x = c+y) :
    b = c ∧ j%2 = k%2 := by
  obtain ⟨_,a1,a2,_,a3,_⟩ := sizes hk j 0
  obtain ⟨_,b1,b2,_,_,_⟩ := sizes hk k 0
  rcases a with rfl|rfl <;> rcases a' with rfl|rfl
  · unfold big at *
    rcases (show j%2=0 ∨ j%2=1 by omega) with f|f <;>
      rcases (show k%2=0 ∨ k%2=1 by omega) with g|g <;>
      simp [f,g] at * <;> omega
  · omega
  · omega
  · unfold little at *
    rcases (show j%2=0 ∨ j%2=1 by omega) with f|f <;>
      rcases (show k%2=0 ∨ k%2=1 by omega) with g|g <;>
      simp [f,g] at * <;> omega

variable {d K H : ℕ} {w : ℕ → Fin (d+1)}

theorem common_key {s m p i b i' b' j k : ℕ}
    (hk : 0 < K) (a : keys K j b) (a' : keys K k b')
    (l : Has w K H s m i b) (r : Has w K H (s+p) m i' b')
    (h : Match w s p m) (long : 2*H < m) :
    i = i' ∧ b=b' ∧ j%2=k%2 := by
  obtain ⟨f,n,g,l1,l2,_,u⟩ := l
  obtain ⟨f',n',g',r1,r2,_,_⟩ := r
  obtain ⟨z,t,hz,ht,q,v,e,rfl⟩ := g.align g' hk h l1 l2 r1 r2 (by omega)
  have read := g.read g' hk h l2 r2 q e ht hz (L:=1) (by rw [Nat.one_mul]; omega) 0 (by decide)
  exact ⟨rfl, tag_equal hk a a' (label_lt hk _) (label_lt hk _) read⟩

theorem merge {F : ℕ → ℕ} {C : ℕ} (hk : 0 < K) (hc : 0 < C)
    (zero : F 0 = 0) (grow : ∀ j, F j + K*F j + (j+1) ≤ F (j+1))
    (st : ∀ j, Zone w K H (F j) (F (j+1)) C (fun _ _ _ b => keys K j b)) :
    ∃ P, GlobalCover P (3*C) ∧
    (∀ a r x l, P a r → a ≤ x → x+l ≤ a+r → P x l) ∧
    ∀ x m p, 0 < p → P x m → P (x+p) m → Match w x p m → Score K H m p := by
  classical
  let R := fun j => Classical.choose (st j)
  have valid (j : ℕ) : Valid w K H (F j) (F (j+1)) (R j) := (Classical.choose_spec (st j)).1
  have cov (j : ℕ) : Cover (Seg (R j)) (F j) (F (j+1)) C := (Classical.choose_spec (st j)).2.1
  have tags (j : ℕ) : ∀ x m i b, R j x m i b → keys K j b :=
    (Classical.choose_spec (st j)).2.2
  let P := fun x m => ∃ j, Seg (R j) x m
  have mono : Monotone F := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | @step b _ ih => change F a ≤ F (b+1); have := grow b; omega
  have pos (j : ℕ) : j ≤ F j := by
    cases j with
    | zero => omega
    | succ j => have := grow j; omega
  have growth (j : ℕ) : 2*F j ≤ F (j+1) := by
    have := grow j
    have h : F j ≤ K*F j := by simpa using Nat.mul_le_mul_right (F j) hk
    omega
  have covers (j : ℕ) : Cover P (F j) (F (j+1)) C := by
    intro x y m a b c e
    obtain ⟨z,g,l,t⟩ := cov j x y m a b c e
    exact ⟨z,g,l,j,t⟩
  refine ⟨P,growing_cover F zero pos growth covers hc,?_,?_⟩
  · rintro a r x l ⟨j,i,b,h⟩ e g
    exact ⟨j,i,b,(valid j).down _ _ _ _ _ _ h e g⟩
  · rintro x m p hp ⟨j,i,b,h⟩ ⟨k,i',b',h'⟩ hm
    by_cases long : 2*H < m
    · obtain ⟨l,u,v⟩ := (valid j).data _ _ _ _ h
      obtain ⟨l',u',v'⟩ := (valid k).data _ _ _ _ h'
      obtain ⟨rfl,rfl,t⟩ := common_key hk (tags j _ _ _ _ h) (tags k _ _ _ _ h') v v' hm long
      rcases Nat.lt_trichotomy j k with lt|rfl|gt
      · have far : j+2 ≤ k := by omega
        have : F (j+1+1) ≤ F k := mono far
        have a := grow (j+1)
        have g := Nat.mul_le_mul_left K (show m ≤ F (j+1) by omega)
        unfold Score; omega
      · exact (valid j).safe _ _ _ _ _ hp h h' hm
      · have := mono (show k+1 ≤ j by omega)
        omega
    · have u := Nat.mul_le_mul_left K (show m ≤ 2*H by omega)
      rw [show K*(2*H)=2*(K*H) by ring] at u
      unfold Score
      rw [Nat.mul_assoc 6]
      omega

theorem affine_of_merge {C : ℕ} (_hk : 0 < K) (hc : 0 < C)
    (a : ∃ P, GlobalCover P C ∧
    (∀ a r x l, P a r → a ≤ x → x+l ≤ a+r → P x l) ∧
    ∀ x m p, 0 < p → P x m → P (x+p) m → Match w x p m → Score K H m p) :
    Affine w K (C*C*16) := by
  obtain ⟨P,c,sub,safe⟩ := a
  refine ⟨C*C*(6*K*H+K),?_⟩
  intro s p m hp h
  let r := m/(C*C)
  have hcc := Nat.mul_pos hc hc
  have hi : m ≤ C*C*(r+1) := by
    have := Nat.mod_lt m hcc
    have := Nat.div_add_mod m (C*C)
    unfold r; rw [Nat.mul_add,Nat.mul_one]; omega
  have bound : K*r ≤ 16*p+6*K*H := by
    by_cases hr : 0 < r
    · have le : C*(C*r) ≤ m := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le _ _
      obtain ⟨x,l,u,e⟩ := two_sided c sub hc hr le h
      exact safe x r p hp l u e
    · rw [Nat.eq_zero_of_not_pos hr,Nat.mul_zero]; omega
  calc
    _ ≤ K*(C*C*(r+1)) := Nat.mul_le_mul_left _ hi
    _ = C*C*(K*r+K) := by ring
    _ ≤ C*C*((16*p+6*K*H)+K) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end WordsLower
