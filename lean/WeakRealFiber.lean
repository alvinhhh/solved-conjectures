import WeakRealNorm

namespace WeakReal
noncomputable section

/-- Connectivity of the graph with edges of weight at most C, via cuts. -/
def Connected (p : ℝ) (a b x : ℕ) (C : ℝ) : Prop :=
  ∀ A : ℕ → ℕ → Prop,
    (∀ i j u v, a*i+b*j=x → a*u+b*v=x → weight p i j u v ≤ C → (A i j ↔ A u v)) →
    ∀ i j u v, a*i+b*j=x → a*u+b*v=x → (A i j ↔ A u v)

def Degree (p : ℝ) (a b x : ℕ) (D : ℝ) : Prop :=
  0 ≤ D ∧ Connected p a b x D ∧ ∀ c, 0 ≤ c → Connected p a b x c → D ≤ c

def level (a b k : ℕ) := a*(b*k)+b

variable {p C : ℝ} {a b k : ℕ}

theorem coordinates (ha : 2 ≤ a) (hab : a < b) (hc : Nat.Coprime a b)
    {i j : ℕ} (e : a*i+b*j = level a b k) :
    ∃ m, m ≤ k ∧ i = b*m ∧ j = 1+a*(k-m) := by
  have hb : 0 < b := by omega
  have hh : level a b k = b*(a*k+1) := by unfold level;ring
  rw [hh] at e
  have hd : b ∣ a*i + b*j := by rw [e];exact dvd_mul_right _ _
  have hi := hc.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_left (dvd_mul_right b j)).mp hd)
  obtain ⟨m,rfl⟩ := hi
  have he : a*m+j = a*k+1 := by
    apply Nat.eq_of_mul_eq_mul_left hb
    nlinarith only [e]
  have hm : m ≤ k := by
    by_contra! ht
    have h := Nat.mul_le_mul_left a (show k+1 ≤ m by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  have := Nat.mul_le_mul_left a hm
  exact ⟨m,hm,rfl,by rw [Nat.mul_sub];omega⟩

theorem bounded (hp : 1 < p) (ha : 2 ≤ a) (hab : a < b)
    (hc : Nat.Coprime a b) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ C < b ∧ ∀ k ≤ K, Connected p a b (level a b k) C := by
  classical
  let edge := fun w : Fin (b*K+1) × Fin (a*K+1) =>
    weight p (w.1.val+b) (w.2.val+1) w.1.val (w.2.val+1+a)
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ edge Finset.univ_nonempty
  have hb : 0 < b := by omega
  refine ⟨max 0 (edge w),le_max_left _ _,max_lt (by positivity) ?_,?_⟩
  · exact adjacent hp (by omega) hab _ _ (by omega)
  intro k hk A step
  have aux (i j : ℕ) (e : a*i+b*j = level a b k) : A i j ↔ A 0 (a*k+1) := by
    induction i using Nat.strong_induction_on generalizing j with
    | h i ih =>
      obtain ⟨m,hm,hei,hej⟩ := coordinates ha hab hc e
      by_cases hz : m = 0
      · subst m
        rw [hei,hej,Nat.mul_zero,Nat.sub_zero,add_comm 1]
      have hle : b ≤ i := hei.symm ▸ Nat.le_mul_of_pos_right b (by omega)
      let u := i-b
      have eu : u+b = i := Nat.sub_add_cancel hle
      have f : a*u+b*(j+a) = level a b k := by
        nlinarith only [congrArg (a * ·) eu,e]
      have hi := Nat.mul_le_mul_left b (hm.trans hk)
      have hj := Nat.mul_le_mul_left a (show k-m ≤ K by omega)
      let r : Fin (b*K+1) × Fin (a*K+1) := (⟨u,by omega⟩,⟨j-1,by omega⟩)
      have el : weight p (u+b) (j-1+1) u (j-1+1+a) ≤ max 0 (edge w) :=
        le_trans (hw r (Finset.mem_univ r)) (le_max_right _ _)
      rw [eu,Nat.sub_add_cancel (show 1 ≤ j by omega)] at el
      exact (step _ _ _ _ e f el).trans (ih u (by omega) (j+a) f)
  intro i j u v e f
  exact (aux i j e).trans (aux u v f).symm

theorem corner (hp : 1 < p) (ha : 2 ≤ a) (hab : a < b) (hc : Nat.Coprime a b)
    (conn : Connected p a b (level a b (k+1)) C) :
    len p (b*(k+1)) 1 ≤ len p (b*k) 1 + C := by
  by_contra! small
  let A := fun i _ : ℕ => i = b*(k+1)
  have step : ∀ i j u v, a*i+b*j=level a b (k+1) → a*u+b*v=level a b (k+1) →
      weight p i j u v ≤ C → (A i j ↔ A u v) := by
    intro i j u v e f h
    obtain ⟨r,hr,rfl,rfl⟩ := coordinates ha hab hc e
    obtain ⟨s,hs,rfl,rfl⟩ := coordinates ha hab hc f
    have hb : 0 < b := by omega
    unfold A
    unfold weight at h
    constructor
    · intro h₁
      have ht := Nat.eq_of_mul_eq_mul_left hb h₁
      subst r
      by_contra ne
      have le := Nat.mul_le_mul_left b (show s ≤ k by
        by_contra! g;have : s = k+1 := by omega
        exact ne (by rw [this]))
      simp only [Nat.sub_self,mul_zero,add_zero] at h
      have h₂ := mono hp (le_trans (min_le_right (b*(k+1)) _) le) (min_le_left 1 (1 + a*(k+1-s)))
      linarith [le_max_left (len p (b*(k+1)) 1) (len p (b*s) (1+a*(k+1-s)))]
    · intro h₁
      have ht := Nat.eq_of_mul_eq_mul_left hb h₁
      subst s
      by_contra ne
      have le := Nat.mul_le_mul_left b (show r ≤ k by
        by_contra! g;have : r = k+1 := by omega
        exact ne (by rw [this]))
      simp only [Nat.sub_self,mul_zero,add_zero] at h
      have h₂ := mono hp (le_trans (min_le_left _ (b*(k+1))) le) (min_le_right (1 + a*(k+1-r)) 1)
      linarith [le_max_right (len p (b*r) (1+a*(k+1-r))) (len p (b*(k+1)) 1)]
  have he := (conn A step (b*(k+1)) 1 0 (a*(k+1)+1) (by unfold level;ring)
    (by unfold level;ring)).mp rfl
  have he' : 0 = b*(k+1) := he
  have : 0 < b := by omega
  exact (Nat.mul_pos this (Nat.succ_pos k )).ne he'

end
end WeakReal
