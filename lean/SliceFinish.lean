import SliceReduction
import TernaryHyperplane
import TernaryFourier

/-! The large-set induction step over a finite ternary vector space. -/
open Finset TernaryHyperplane
universe u
namespace TernarySlice

variable {V : Type u} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A nonzero form with as few outside shifts as possible. -/
theorem min_outside (A : Finset V) (h : 1 < Fintype.card V) :
    ∃ f : V →ₗ[ZMod 3] ZMod 3, f ≠ 0 ∧
      ∀ g : V →ₗ[ZMod 3] ZMod 3, g ≠ 0 →
        (A.filter fun v => f v ≠ 0).card ≤ (A.filter fun v => g v ≠ 0).card := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h
  let e := (Module.Basis.ofVectorSpace (ZMod 3) V).toDualEquiv
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hne : e v ≠ 0 := fun he => hv (e.injective (he.trans (map_zero e).symm))
  let P (n : ℕ) := ∃ f : V →ₗ[ZMod 3] ZMod 3, f ≠ 0 ∧ (A.filter fun x => f x ≠ 0).card = n
  have hex : ∃ n, P n := ⟨_, e v, hne, rfl⟩
  obtain ⟨f,hf,hcard⟩ := Nat.find_spec hex
  refine ⟨f,hf,fun g hg => ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨g,hg,rfl⟩

omit [Module (ZMod 3) V] [Fintype V] in
theorem count_le_loss_iff (A B : Finset V) (n : ℕ) :
    (n : ℝ) ≤ loss A B ↔ n ≤ ∑ v ∈ A, (B.filter fun x => x + v ∉ B).card := by
  unfold loss shiftLoss
  rw [← Nat.cast_sum, Nat.cast_le]

/-- The real Fourier estimate and the geometric decomposition use exactly
the same unrounded outside count. Only one scale is queried for all slices. -/
theorem real_three {q L N s t a b x y z : ℕ} {D dx dy dz : ℝ}
    (hq : 0 < q) (he : L = 3*q)
    (hN : 9*L ≤ N) (ht : 2*L < t) (ht' : 2*t ≤ N) (hs : L ≤ s) (hs' : s ≤ 3*L)
    (hab : a+b=s) (hsum : x+y+z=t)
    (hf : (3:ℝ)/2*b*t*(1-(t:ℝ)/N) ≤ D)
    (hg : dx + dy + dz + (b:ℝ)*spread x y z ≤ D)
    (ih : 25*L ≤ 28*a → ∀ k : ℕ, (k = q ∨ k = L) → k < a → a ≤ 3*k →
      (countTarget k a x : ℝ) ≤ dx ∧ (countTarget k a y : ℝ) ≤ dy ∧
        (countTarget k a z : ℝ) ≤ dz) :
    (countTarget L s t : ℝ) ≤ D := by
  have hL : 0 < L := by omega
  rw [← target_count hL hs]
  rcases le_total (target L s t) D with h | h
  · exact h
  obtain ⟨ha, hc⟩ := obstruction_real (x:=(x:ℝ)) (y:=(y:ℝ)) (z:=(z:ℝ))
    (by exact_mod_cast hL) (by exact_mod_cast hN) (by exact_mod_cast ht)
    (by exact_mod_cast ht') (by exact_mod_cast hs) (by exact_mod_cast hs')
    (Nat.cast_nonneg _) (by exact_mod_cast hsum) (hf.trans h)
  have hab' : (s:ℝ)-b = a := sub_eq_iff_eq_add.mpr (by exact_mod_cast hab.symm)
  rw [hab'] at ha hc
  have ha' : 25*L ≤ 28*a := by exact_mod_cast ha
  have hqa : q < a := by omega
  rw [inner_strict hq he hqa, inner_strict hq he hqa, inner_strict hq he hqa] at hc
  apply hc.trans
  refine le_trans (add_le_add ?_ le_rfl) hg
  by_cases hla : L < a
  · simp only [ite_eq_left hla]
    obtain ⟨hx,hy,hz⟩ := ih ha' L (Or.inr rfl) hla (by omega)
    exact add_le_add (add_le_add hx hy) hz
  · simp only [ite_eq_right hla]
    obtain ⟨hx,hy,hz⟩ := ih ha' q (Or.inl rfl) hqa (by omega)
    exact add_le_add (add_le_add hx hy) hz

/-- It suffices to invoke induction on the three actual slices in the
kernel of a minimizing form, at one valid scale above the threshold. -/
theorem hyperplane_step_kernel (A B : Finset V) {q L : ℕ}
    (hq : 0 < q) (he : L = 3*q)
    (hN : 9*L ≤ Fintype.card V) (ht : 2*L < B.card) (ht' : 2*B.card ≤ Fintype.card V)
    (hs : L ≤ A.card) (hs' : A.card ≤ 3*L)
    (ih : ∀ (f : V →ₗ[ZMod 3] ZMod 3) (hf : f ≠ 0),
      letI : Fintype f.ker := Fintype.ofFinite _
      let C := slice f hf A 0
      (∀ g : V →ₗ[ZMod 3] ZMod 3, g ≠ 0 →
        (A.filter fun v => f v ≠ 0).card ≤ (A.filter fun v => g v ≠ 0).card) →
      3 * Fintype.card f.ker = Fintype.card V →
      Module.finrank (ZMod 3) f.ker + 1 = Module.finrank (ZMod 3) V →
      25*L ≤ 28*C.card →
      ∀ k : ℕ, (k = q ∨ k = L) → k < C.card → C.card ≤ 3*k →
        ∀ i : ZMod 3, (countTarget k C.card (slice f hf B i).card : ℝ) ≤
          loss C (slice f hf B i)) :
    (countTarget L A.card B.card : ℝ) ≤ loss A B := by
  obtain ⟨f,hf,hmin⟩ := min_outside A (by omega)
  let : Fintype f.ker := Fintype.ofFinite _
  let b := (A.filter fun v => f v ≠ 0).card
  have hfour := Ternary.fourier_lower_bound A B (b : ℝ)
    (fun g hg => Nat.cast_le.mpr (hmin g hg))
  obtain ⟨hcard,_,_,hab,_,_,_,hsum,hgeom⟩ := three_slice_reduction f hf A B
  refine real_three hq he hN ht ht' hs hs' hab hsum hfour hgeom ?_
  intro ha k hk hk₁ hk₂
  have h := ih f hf hmin hcard (finrank_ker f hf) ha k hk hk₁ hk₂
  exact ⟨h 0,h 1,h 2⟩

/-- Dimension induction in the real-valued loss convention. -/
theorem hyperplane_step_real (A B : Finset V) {q L : ℕ}
    (hq : 0 < q) (he : L = 3*q)
    (hN : 9*L ≤ Fintype.card V) (ht : 2*L < B.card) (ht' : 2*B.card ≤ Fintype.card V)
    (hs : L ≤ A.card) (hs' : A.card ≤ 3*L)
    (ih : ∀ (W : Type u) [AddCommGroup W] [Module (ZMod 3) W] [Fintype W] [DecidableEq W],
      3 * Fintype.card W = Fintype.card V →
      Module.finrank (ZMod 3) W + 1 = Module.finrank (ZMod 3) V →
      ∀ (C D : Finset W) (k : ℕ), (k = q ∨ k = L) → k < C.card → C.card ≤ 3*k →
        (countTarget k C.card D.card : ℝ) ≤ loss C D) :
    (countTarget L A.card B.card : ℝ) ≤ loss A B := by
  apply hyperplane_step_kernel A B hq he hN ht ht' hs hs'
  intro f hf
  let : Fintype f.ker := Fintype.ofFinite _
  intro C _ hcard hdim _ k hk hk₁ hk₂ i
  exact ih f.ker hcard hdim C (slice f hf B i) k hk hk₁ hk₂

/-- Dimension induction with natural counts on both sides. -/
theorem hyperplane_step (A B : Finset V) {q L : ℕ}
    (hq : 0 < q) (he : L = 3*q)
    (hN : 9*L ≤ Fintype.card V) (ht : 2*L < B.card) (ht' : 2*B.card ≤ Fintype.card V)
    (hs : L ≤ A.card) (hs' : A.card ≤ 3*L)
    (ih : ∀ (W : Type u) [AddCommGroup W] [Module (ZMod 3) W] [Fintype W] [DecidableEq W],
      3 * Fintype.card W = Fintype.card V →
      Module.finrank (ZMod 3) W + 1 = Module.finrank (ZMod 3) V →
      ∀ (C D : Finset W) (k : ℕ), (k = q ∨ k = L) → k < C.card → C.card ≤ 3*k →
        countTarget k C.card D.card ≤ ∑ v ∈ C, (D.filter fun x => x + v ∉ D).card) :
    countTarget L A.card B.card ≤ ∑ v ∈ A, (B.filter fun x => x + v ∉ B).card := by
  apply (count_le_loss_iff A B _).mp
  apply hyperplane_step_real A B hq he hN ht ht' hs hs'
  intro W _ _ _ _ hcard hdim C D k hk hk₁ hk₂
  exact (count_le_loss_iff C D _).mpr (ih W hcard hdim C D k hk hk₁ hk₂)

/-- Specialization for strong induction on the size of the ambient space.
The previous exponent and the current one are the only two needed. -/
theorem hyperplane_step_pow (A B : Finset V) {d L : ℕ}
    (he : L = 3^(d+1))
    (hN : 9*L ≤ Fintype.card V) (ht : 2*L < B.card) (ht' : 2*B.card ≤ Fintype.card V)
    (hs : L ≤ A.card) (hs' : A.card ≤ 3*L)
    (ih : ∀ (W : Type u) [AddCommGroup W] [Module (ZMod 3) W] [Fintype W] [DecidableEq W],
      Fintype.card W < Fintype.card V →
      ∀ (C D : Finset W) (j : ℕ), (j = d ∨ j = d+1) → 3^j < C.card → C.card ≤ 3*3^j →
        (countTarget (3^j) C.card D.card : ℝ) ≤ loss C D) :
    (countTarget L A.card B.card : ℝ) ≤ loss A B := by
  have hq : 0 < 3^d := pow_pos (by decide) _
  have hL : L = 3*3^d := by rw [he, pow_succ, Nat.mul_comm]
  apply hyperplane_step_real A B hq hL hN ht ht' hs hs'
  intro W _ _ _ _ hcard _ C D k hk
  have hlt : Fintype.card W < Fintype.card V := by omega
  rcases hk with rfl | rfl
  · exact ih W hlt C D d (Or.inl rfl)
  · rw [he]
    exact ih W hlt C D (d+1) (Or.inr rfl)

end TernarySlice
