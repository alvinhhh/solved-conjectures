import PeakAttach

/-! A sliding sum converts eventual monotonicity along arithmetic progressions
    into simultaneous stabilization on every residue class. -/
namespace PeakChain
open Finset

private theorem stabilize (f : ℕ → ℕ) (N p : ℕ) (h : ∀ n, N < n → f (n+p) ≤ f n) :
    ∃ m, ∀ n, m ≤ n → f (n+p) = f n := by
  classical
  let F := fun n => ∑ i ∈ range p, f (n+i)
  have slide (n : ℕ) : F (n+1) + f n = F n + f (n+p) := by
    unfold F
    clear h
    induction p with
    | zero => simp
    | succ q ih =>
      rw [sum_range_succ, sum_range_succ]
      rw [show n+1+q = n+(q+1) by omega]
      omega
  have hex : ∃ y, ∃ i, N < i ∧ F i = y := ⟨_,N+1,by omega,rfl⟩
  obtain ⟨m,hm,e⟩ := Nat.find_spec hex
  have low : ∀ j, N < j → F m ≤ F j := by
    intro j hj
    rw [e]
    exact Nat.find_min' hex ⟨j,hj,rfl⟩
  have eq : ∀ j, m ≤ j → F j = F m := by
    intro j hj
    induction j with
    | zero => omega
    | succ k ih =>
      rcases hj.eq_or_lt with hkm | hkm
      · rw [hkm]
      · have he := ih (by omega)
        have hs := slide k
        have hl := low (k+1) (by omega)
        have hk := h k (by omega)
        change F (k+1) = F m
        omega
  refine ⟨m,fun n hn => ?_⟩
  have := slide n
  have := eq n hn
  have := eq (n+1) (by omega)
  omega

variable {ι : Type*} [Fintype ι] {a : ι → ℕ}

/-- A finite chain entirely inside the fiber, starting at a fixed vertex. -/
inductive Path (a : ι → ℕ) (n h : ℕ) (x : ι → ℕ) : (ι → ℕ) → Prop where
  | start : mass a x = n → Path a n h x x
  | next {u v} : Path a n h x u → mass a u = n → mass a v = n → weak u v ≤ h → Path a n h x v

theorem paths (a : ι → ℕ) (n h : ℕ) :
    Connected a n h ↔ ∀ x y, mass a x = n → mass a y = n → Path a n h x y := by
  constructor
  · intro conn x y hx hy
    have edges : ConstantEdges a n h (Path a n h x) := by
      intro u v hu hv huv
      have rev : weak v u = weak u v := by
        have e : (fun i => min (v i) (u i)) = (fun i => min (u i) (v i)) :=
          funext fun _ => min_comm _ _
        dsimp only [weak]
        rw [e,max_comm]
      exact ⟨fun f => f.next hu hv huv,fun f => f.next hv hu (rev ▸ huv)⟩
    exact (conn _ edges x y hx hy).mp (.start hx)
  · intro paths C he x y hx hy
    have q := paths x y hx hy
    clear hy
    induction q with
    | start => rfl
    | next _ hu hv e ih => exact ih.trans (he _ _ hu hv e)

theorem step [Nontrivial ι] (ha : ∀ i, 0 < a i) (p : ℕ)
    (ht : total a ∣ p) (hd : ∀ i, a i ∣ p)
    (n : ℕ) (hn : total a * (3*p + 2*p*total a) < n) :
    degree a ha (n+p) ≤ degree a ha n := by
  obtain ⟨t,ht⟩ := ht
  exact (threshold ha (n+p)).2 _ (propagate ha ht.symm hd hn (threshold ha n).1)

theorem periodic [Nontrivial ι] (ha : ∀ i, 0 < a i) (p : ℕ)
    (ht : total a ∣ p) (hd : ∀ i, a i ∣ p) :
    ∃ m, ∀ n, m ≤ n → degree a ha (n+p) = degree a ha n :=
  stabilize (degree a ha) _ p (step ha p ht hd)

/-- A positive period exists for every finite nonempty list of positive weights.
    The degree is zero on empty and singleton fibers. -/
theorem eventual [Nonempty ι] (ha : ∀ i, 0 < a i) :
    ∃ p > 0, ∃ m, ∀ n, m ≤ n → degree a ha (n+p) = degree a ha n := by
  classical
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  rcases subsingleton_or_nontrivial ι with hs | hn
  · have zero (n : ℕ) : degree a ha n = 0 := by
      refine Nat.eq_zero_of_le_zero ((threshold ha n).2 0 ?_)
      intro C _ x y hx hy
      have em (v : ι → ℕ) : mass a v = a i * v i := by
        have e : univ = ({i} : Finset ι) := by
          ext j
          simp [Subsingleton.elim j i]
        simp [mass,e]
      rw [em] at hx hy
      have hxy := Nat.eq_of_mul_eq_mul_left (ha i) (hx.trans hy.symm)
      have : x = y := funext fun j => by rw [Subsingleton.elim j i,hxy]
      rw [this]
    exact ⟨1,by decide,0,fun n _ => by rw [zero,zero]⟩
  · refine ⟨total a * ∏ j, a j, Nat.mul_pos ((ha i).trans_le (small_term a i))
      (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (ha j).ne')),periodic ha _ (dvd_mul_right _ _) ?_⟩
    intro j
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem a (mem_univ j)) _

end PeakChain
