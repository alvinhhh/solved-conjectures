import FourBase
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace FourPerm

private def fsEquiv (α : Type) (n : ℕ) : (Fin (n+1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.tail]
  right_inv p := by
    rcases p with ⟨a,f⟩
    simp

private theorem fsSum {α : Type} [Fintype α] (n : ℕ) (f : (Fin (n+1) → α) → ℝ) :
    ∑ z, f z = ∑ a, ∑ z, f (Fin.cons a z) := by
  rw [← (fsEquiv α n).symm.sum_comp f]
  change ∑ p : α × (Fin n → α), f (Fin.cons p.1 p.2) = _
  exact Fintype.sum_prod_type _

theorem poly_le {d : ℕ} {A : X d → ℝ} (hd : 0 < d) (p : Poly A) (x : X d) : A x ≤ 1 := by
  let i : Fin d := ⟨0, hd⟩
  have h := Finset.single_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => p.1 (Function.update x i v))
    (Finset.mem_univ (x i))
  simpa only [Function.update_eq_self] using (le_trans h (le_of_eq (p.2 x i)))

private theorem consUpdate {n : ℕ} (v w : V) (z : X n) (i : Fin n) :
    Function.update (Fin.cons v z : X (n+1)) i.succ w = (Fin.cons v (Function.update z i w) : X (n+1)) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · have hz : (0 : Fin (n+1)) ≠ i.succ := by
      intro h
      have hh := congrArg Fin.val h
      change 0 = i.val + 1 at hh
      omega
    simp [Function.update, hz]
  · intro k; simp [Function.update]

private theorem slicePoly {n : ℕ} {A : X (n+1) → ℝ} (p : Poly A) (v : V) :
    Poly (fun z => A (Fin.cons v z)) := by
  constructor
  · intro z; exact p.1 _
  · intro z i
    have h := p.2 (Fin.cons v z) i.succ
    simpa only [consUpdate] using h

private theorem lineHead {n : ℕ} {A : X (n+1) → ℝ} (p : Poly A) (z : X n) :
    ∑ v : V, A (Fin.cons v z) = 1 := by
  have h := p.2 (Fin.cons (0 : V) z) 0
  have e (v : V) : Function.update (Fin.cons (0 : V) z : X (n+1)) (0 : Fin (n+1)) v = (Fin.cons v z : X (n+1)) := by
    funext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k; simp
  simpa only [e] using h

private theorem nzSum (f : V → ℝ) : ∑ h : NZ, f h.val = ∑ v : V, f v - f 0 := by
  have h := Finset.sum_subtype (F := (inferInstance : Fintype NZ)) (Finset.univ.erase (0 : V)) (by simp : ∀ v : V, v ∈ Finset.univ.erase (0 : V) ↔ v ≠ 0) f
  have e := Finset.sum_erase_add (Finset.univ : Finset V) f (Finset.mem_univ (0 : V))
  linarith

private theorem nzTranslate (f : V → ℝ) (v : V) :
    ∑ h : NZ, f (v + h.val) = ∑ w : V, f w - f v := by
  have h := nzSum (fun w => f (v+w))
  have e := Equiv.sum_comp (Equiv.addLeft v) f
  change (∑ w : V, f (v+w)) = ∑ w : V, f w at e
  rw [e] at h
  simpa only [add_zero] using h

theorem poly_sum {d : ℕ} {A : X d → ℝ} (hd : 0 < d) (p : Poly A) :
    ∑ x, A x = (4:ℝ)^d / 4 := by
  cases d with
  | zero => omega
  | succ n =>
    rw [fsSum]
    rw [Finset.sum_comm]
    simp_rw [lineHead p]
    simp [Fintype.card_pi, pow_succ]

private def cross {n : ℕ} (A D : X n → ℝ) (x : X n) : ℝ :=
  ∑ h : Dir n, ∑ t : Mask n, A (x + frag h t) * D (x + vec h + frag h t)

private theorem consAdd {n : ℕ} (a b : V) (x y : X n) :
    (Fin.cons a x : X (n+1)) + Fin.cons b y = Fin.cons (a+b) (x+y) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro i; simp

private theorem consFrag {n : ℕ} (h0 : NZ) (h : Dir n) (t0 : Fin 2) (t : Mask n) :
    frag (Fin.cons h0 h) (Fin.cons t0 t) =
      (Fin.cons (if t0=0 then 0 else h0.val) (frag h t) : X (n+1)) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [frag]
  · intro i; simp [frag]

private theorem consVec {n : ℕ} (h0 : NZ) (h : Dir n) :
    vec (Fin.cons h0 h) = (Fin.cons h0.val (vec h) : X (n+1)) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [vec]
  · intro i; simp [vec]

private theorem crossSucc {n : ℕ} (A D : X (n+1) → ℝ) (v : V) (x : X n) :
    cross A D (Fin.cons v x) =
      ∑ h0 : NZ, ∑ t0 : Fin 2,
        cross (fun z => A (Fin.cons (v + if t0=0 then 0 else h0.val) z))
          (fun z => D (Fin.cons (v+h0.val + if t0=0 then 0 else h0.val) z)) x := by
  unfold cross
  rw [fsSum]
  simp_rw [fsSum]
  simp_rw [consFrag, consVec, consAdd]
  apply Finset.sum_congr rfl
  intro h0 _
  exact Finset.sum_comm

private def q (c l r a b : ℝ) : ℝ := c + l*(a+b-1/2) + r*(a-1/4)*(b-1/4)

private theorem localStep (F G : V → ℝ) (hF : ∑ v, F v = 1) (hG : ∑ v, G v = 1)
    (v : V) (c l r : ℝ) :
    (∑ h : NZ, (q c l r (F v) (G (v+h.val)) + q c l r (F (v+h.val)) (G v))) =
      6*c + 2*l*(F v+G v-1/2) - 2*r*(F v-1/4)*(G v-1/4) := by
  have hf := nzTranslate F v
  have hg := nzTranslate G v
  rw [hF] at hf
  rw [hG] at hg
  have e (h : NZ) : q c l r (F v) (G (v+h.val)) + q c l r (F (v+h.val)) (G v) =
      (l+r*(G v-1/4))*F (v+h.val) + (l+r*(F v-1/4))*G (v+h.val) +
      (2*c+l*(F v+G v-1)-r*(F v+G v-1/2)/4) := by
    unfold q
    ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hf, hg, show Fintype.card NZ = 3 by decide]
  norm_num only [Nat.cast_ofNat]
  ring

private theorem crossEq (n : ℕ) {A D : X n → ℝ} (pA : Poly A) (pD : Poly D) (x : X n) :
    cross A D x = q ((6:ℝ)^n/16) ((2:ℝ)^n/4) ((-2:ℝ)^n) (A x) (D x) := by
  induction n with
  | zero =>
    have h1 (h : Dir 0) (t : Mask 0) : x + frag h t = x := Subsingleton.elim _ _
    have h2 (h : Dir 0) (t : Mask 0) : x + vec h + frag h t = x := Subsingleton.elim _ _
    simp only [cross, h1, h2]
    simp [q]
    ring
  | succ n ih =>
    have hs (v w : V) :
        cross (fun z => A (Fin.cons v z)) (fun z => D (Fin.cons w z)) (Fin.tail x) =
        q ((6:ℝ)^n/16) ((2:ℝ)^n/4) ((-2:ℝ)^n)
          (A (Fin.cons v (Fin.tail x))) (D (Fin.cons w (Fin.tail x))) :=
      ih (slicePoly pA v) (slicePoly pD w) (Fin.tail x)
    conv_lhs => rw [← Fin.cons_self_tail x, crossSucc]
    simp_rw [hs, Fin.sum_univ_two]
    have et (v : V) (h : NZ) : v+h.val+h.val = v := by rw [add_assoc, V_twice, add_zero]
    simp only [ite_true, add_zero]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, et]
    have e := localStep (fun v => A (Fin.cons v (Fin.tail x)))
      (fun v => D (Fin.cons v (Fin.tail x))) (lineHead pA _) (lineHead pD _) (x 0)
      ((6:ℝ)^n/16) ((2:ℝ)^n/4) ((-2:ℝ)^n)
    rw [e]
    simp only [Fin.cons_self_tail, q, pow_succ]
    ring

theorem opposite_eq {d : ℕ} {A : X d → ℝ} (p : Poly A) (x : X d) :
    opposite A x = score d (A x) := by
  have h := crossEq d p p x
  change opposite A x = _ at h
  rw [h]
  unfold q score
  ring

end FourPerm

#print axioms FourPerm.poly_le
#print axioms FourPerm.poly_sum
#print axioms FourPerm.opposite_eq
