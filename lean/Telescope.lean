import Coeff
import CycleDef

namespace GLT
open Finset

def diff (f : SeqQ) (t : ℤ) : ℚ := f t - f (t-1)

lemma pol_delta (b : List ℕ) (j : ℕ) (f : SeqQ) :
    pol b j (diff f) = diff (pol b j f) := by
  funext t
  induction b generalizing j t with
  | nil => simp [pol, diff]
  | cons a b ih =>
    cases j with
    | zero =>
      rw [pol_zero,pol_zero]
      unfold diff
      rw [seg_delta,seg_of_delta]
    | succ j =>
      rw [pol_cons,ih,show pol b j (diff f) = diff (pol b j f) by exact funext (ih j)]
      unfold diff
      rw [pol_cons,pol_cons,seg_of_delta,← seg_delta]
      ring

lemma pol_scale (b : List ℕ) (j : ℕ) (c : ℚ) (f : SeqQ) (t : ℤ) :
    pol b j (fun s => c*f s) t = c*pol b j f t := by
  induction b generalizing j t with
  | nil => simp [pol]
  | cons a b ih =>
    cases j with
    | zero => rw [pol_zero,pol_zero,seg_mul]
    | succ j =>
      rw [pol_cons,pol_cons,ih,show pol b j (fun s => c*f s) =
        fun s => c*pol b j f s by exact funext (ih j),seg_mul,mul_add]

def layer (m : ℕ) : ℕ → ℕ → SeqQ
  | l, 0 => diff (baseStep m l)
  | l, j+1 => diff (layer m (l+1) j)

def expansion (b : List ℕ) (m l k : ℕ) (t : ℤ) : ℚ :=
  ∑ j ∈ range k, (-1:ℚ)^j * pol b j (layer m l j) t

lemma exp_cons (a : ℕ) (b : List ℕ) (m l k : ℕ) (hk : b.length ≤ k) (t : ℤ) :
    expansion (a::b) m l (k+1) t =
    expansion b m l k t +
    (baseStep m l (t-b.sum) - baseStep m l (t-b.sum-a)) -
    expansion b m (l+1) k t + expansion b m (l+1) k (t-a) := by
  have h0 : pol (a::b) 0 (layer m l 0) t = pol b 0 (layer m l 0) t +
      (baseStep m l (t-b.sum) - baseStep m l (t-b.sum-a)) := by
    rw [pol_zero,pol_zero,List.sum_cons,seg_add,layer]
    unfold diff
    rw [seg_of_delta,seg_of_delta]
  have hs : ∀ j : ℕ, (-1:ℚ)^(j+1) * pol (a::b) (j+1) (layer m l (j+1)) t =
      (-1:ℚ)^(j+1) * pol b (j+1) (layer m l (j+1)) t -
      (-1:ℚ)^j * pol b j (layer m (l+1) j) t +
      (-1:ℚ)^j * pol b j (layer m (l+1) j) (t-a) := by
    intro j
    rw [pol_cons,layer,pol_delta b j]
    unfold diff
    rw [seg_of_delta,pow_succ]
    ring
  have base : expansion b m l (k+1) t = expansion b m l k t := by
    simp [expansion,sum_range_succ,pol_high b k hk]
  rw [← base]
  unfold expansion
  rw [sum_range_succ', sum_range_succ' (f:= fun j => (-1:ℚ)^j * pol b j (layer m l j) t)]
  simp only [hs,h0,sum_add_distrib,sum_sub_distrib,pow_zero,one_mul]
  ring

lemma cycle_aux_expansion (b : List ℕ) (m l k : ℕ) (hk : b.length ≤ k) (t : ℤ) :
    cycle b m l t = cycle [] m l (t-b.sum) + expansion b m l k t := by
  induction b generalizing l k t with
  | nil => simp [expansion,pol]
  | cons a b ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp at hk
      rw [cycle_cons,exp_cons a b m l k hk,ih l k hk,ih (l+1) k hk,ih (l+1) k hk,
          ← cycle_nil_step,← cycle_nil_step,List.sum_cons,
          show t-↑(a+b.sum)=t-b.sum-a by omega, show t-a-b.sum=t-b.sum-a by omega]
      ring

lemma ramp_step (j : ℕ) : diff (ramp (j+1)) = ramp j := by
  funext t
  unfold diff ramp
  by_cases ht : t ≤ 0
  · obtain ht|ht := lt_or_eq_of_le ht
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      ring
    · subst t
      simp
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
        show t.toNat+(j+1)=(t.toNat+j)+1 by omega, Nat.choose_succ_succ',
        show (t-1).toNat+(j+1)=t.toNat+j by omega]
    simp

lemma ramp_start : diff (ramp 0) = atZero := by
  funext t
  simp only [diff, ramp, atZero,Nat.choose_zero_right,Nat.cast_one]
  split_ifs <;> first | omega | norm_num

def factorQ (m j : ℕ) : ℚ := 1 / (Nat.choose (m-1+j) j : ℚ) / (m+j : ℚ)

lemma layer_value (m l j : ℕ) :
    layer m l j = fun t => factorQ m (l+j) * diff (ramp l) t := by
  induction j generalizing l with
  | zero =>
    funext t
    rw [layer,Nat.add_zero]
    unfold diff baseStep factorQ
    ring
  | succ j ih =>
    funext t
    rw [layer,ih,ramp_step,show l+1+j=l+(j+1) by omega]
    unfold diff
    ring

lemma cycle_sum (b : List ℕ) (m : ℕ) (t : ℤ) :
    cycle b m 0 t =
    ∑ j ∈ range b.length, (-1:ℚ)^j * (factorQ m j * pol b j atZero t) := by
  rw [cycle_aux_expansion b m 0 b.length le_rfl]
  have hz : cycle [] m 0 (t-b.sum) = 0 := by simp [cycle]
  rw [hz,zero_add]
  apply sum_congr rfl
  intro i _
  rw [layer_value,Nat.zero_add,ramp_start,pol_scale]

end GLT

namespace GLT
open Finset

lemma factorQ_pos (m j : ℕ) (hm : 0 < m) : 0 < factorQ m j := by
  unfold factorQ
  have : 0 < Nat.choose (m-1+j) j := Nat.choose_pos (by omega)
  positivity

lemma factorQ_next (m j : ℕ) (hm : 0 < m) :
    (m + j + 1 : ℚ) * factorQ m (j+1) = (j+1 : ℚ) * factorQ m j := by
  have h := Nat.add_one_mul_choose_eq (m-1+j) j
  rw [show m-1+j+1=m+j by omega] at h
  have e : ((m:ℚ)+j) * (Nat.choose (m-1+j) j : ℚ) =
      (Nat.choose (m+j) (j+1) : ℚ) * (j+1:ℚ) := by exact_mod_cast h
  have p : 0 < Nat.choose (m-1+j) j := Nat.choose_pos (by omega)
  have q : 0 < Nat.choose (m+j) (j+1) := Nat.choose_pos (by omega)
  unfold factorQ
  rw [show m-1+(j+1)=m+j by omega, Nat.cast_add, Nat.cast_one,← add_assoc]
  field_simp
  linarith

lemma alternating_bounds (u : ℕ → ℚ) (hu : ∀ j, 0 ≤ u j)
    (hd : ∀ j, u (j+1) ≤ u j) (k : ℕ) :
    0 ≤ ∑ j ∈ range k, (-1:ℚ)^j * u j ∧
    ∑ j ∈ range k, (-1:ℚ)^j * u j ≤ u 0 := by
  induction k generalizing u with
  | zero => simp [hu]
  | succ k ih =>
    have h := ih (fun j => u (j+1)) (fun j => hu _) (fun j => hd _)
    have he : ∑ j ∈ range (k+1), (-1:ℚ)^j*u j =
        u 0 - ∑ j ∈ range k, (-1:ℚ)^j*u (j+1) := by
      rw [sum_range_succ', sub_eq_add_neg, ← sum_neg_distrib]
      simp only [pow_zero,one_mul]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [he]
    constructor <;> linarith [hd 0]

theorem cycle_bound (b : List ℕ) (m : ℕ) (t : ℤ) (hm : 0<m) (ha : b.sum≤m)
    (ht : 0≤t) (ht' : t<b.sum) : (m:ℚ) * cycle b m 0 t ≤ 1 := by
  let u := fun j => factorQ m j * pol b j atZero t
  have hu : ∀ j, 0 ≤ u j := fun j => mul_nonneg (factorQ_pos m j hm).le (pol_nonneg b j t)
  have hd : ∀ j, u (j+1) ≤ u j := by
    intro j
    apply le_of_mul_le_mul_left _ (show 0 < (m+j+1:ℚ) by positivity)
    calc
      _ = factorQ m j * ((j+1:ℚ) * pol b (j+1) atZero t) := by
        unfold u
        rw [← mul_assoc,factorQ_next m j hm]
        ring
      _ ≤ factorQ m j * (b.sum * pol b j atZero t) :=
        mul_le_mul_of_nonneg_left (pol_ratio b j t) (factorQ_pos m j hm).le
      _ = b.sum * u j := by unfold u; ring
      _ ≤ _ := by
        have h : (b.sum : ℚ) ≤ m := by exact_mod_cast ha
        apply mul_le_mul_of_nonneg_right _ (hu j)
        linarith [show 0 ≤ (j:ℚ) by positivity]
  rw [cycle_sum]
  refine (mul_le_mul_of_nonneg_left (alternating_bounds u hu hd b.length).2
    (show 0 ≤ (m:ℚ) by positivity)).trans ?_
  unfold u
  rw [pol_zero,seg_mass,ite_eq_left ⟨ht,ht'⟩]
  simp [factorQ, show (m:ℚ) ≠ 0 by positivity]

#print axioms cycle_bound
end GLT
