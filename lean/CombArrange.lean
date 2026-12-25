import CombLists
import Mathlib.Data.Nat.Factorization.Basic

/-! Sorting radices in the divisibility lattice and the resulting quotient chain. -/
namespace CombModel

theorem put_product (a : ℕ) (l : List ℕ) : (put a l).prod = a * l.prod := by
  induction l generalizing a with
  | nil => simp [put]
  | cons b l ih =>
    rw [put, List.prod_cons, List.prod_cons, ih, ← mul_assoc, ← mul_assoc,
      mul_comm (Nat.lcm a b), Nat.gcd_mul_lcm]

theorem arrange_product (l : List ℕ) : (arrange l).prod = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [arrange, put_product, ih, List.prod_cons]

theorem put_length (a : ℕ) (l : List ℕ) : (put a l).length = l.length + 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [put, List.length_cons, ih, List.length_cons]

theorem arrange_length (l : List ℕ) : (arrange l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [arrange, put_length, ih, List.length_cons]

/-- Every entry of an insertion divides any common multiple of the inputs. -/
theorem put_dvd {m a : ℕ} {l : List ℕ} (ha : a ∣ m) (hl : ∀ x ∈ l, x ∣ m) :
    ∀ x ∈ put a l, x ∣ m := by
  induction l generalizing a with
  | nil =>
    intro x hx
    rw [put, List.mem_singleton] at hx
    exact hx ▸ ha
  | cons b l ih =>
    intro x hx
    rw [put, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.lcm_dvd ha (hl b List.mem_cons_self)
    · exact ih ((Nat.gcd_dvd_left a b).trans ha)
        (fun y hy => hl y (List.mem_cons_of_mem b hy)) x hx

theorem put_chain (a : ℕ) {l : List ℕ} (hl : l.Pairwise (fun x y => y ∣ x)) :
    (put a l).Pairwise (fun x y => y ∣ x) := by
  induction l generalizing a with
  | nil => exact List.pairwise_singleton _ _
  | cons b l ih =>
    rw [List.pairwise_cons] at hl
    rw [put, List.pairwise_cons]
    exact ⟨put_dvd ((Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b))
      (fun y hy => (hl.1 y hy).trans (Nat.dvd_lcm_right a b)), ih _ hl.2⟩

theorem arrange_chain (l : List ℕ) : (arrange l).Pairwise (fun x y => y ∣ x) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih => exact put_chain a ih

/-- A prime power divides a least common multiple only through one argument. -/
theorem power_lcm {p : ℕ} (hp : p.Prime) (k a b : ℕ) :
    p ^ k ∣ Nat.lcm a b ↔ p ^ k ∣ a ∨ p ^ k ∣ b := by
  constructor
  · intro h
    obtain ⟨u, v, huv, ha, hb⟩ := Nat.exists_coprime a b
    generalize Nat.gcd a b = g at ha hb
    subst ha hb
    rw [Nat.lcm_mul_right, huv.lcm_eq_mul] at h
    by_cases hu : p ∣ u
    · have hv : ¬ p ∣ v := fun hv => hp.one_lt.ne' (Nat.dvd_one.1 (huv ▸ Nat.dvd_gcd hu hv))
      left
      have hc : Nat.Coprime (p ^ k) v := ((hp.coprime_iff_not_dvd).2 hv).pow_left k
      apply hc.dvd_of_dvd_mul_right
      rwa [mul_right_comm]
    · right
      have hc : Nat.Coprime (p ^ k) u := ((hp.coprime_iff_not_dvd).2 hu).pow_left k
      apply hc.dvd_of_dvd_mul_left
      rwa [← mul_assoc]
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

theorem put_hits {p : ℕ} (hp : p.Prime) (k a : ℕ) (l : List ℕ) :
    hits (p ^ k) (put a l) = (if p ^ k ∣ a then 1 else 0) + hits (p ^ k) l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [put, hits, hits, ih]
    simp only [power_lcm hp, Nat.dvd_gcd_iff]
    by_cases ha : p ^ k ∣ a <;> by_cases hb : p ^ k ∣ b <;> simp [ha, hb]

theorem arrange_hits {p : ℕ} (hp : p.Prime) (k : ℕ) (l : List ℕ) :
    hits (p ^ k) (arrange l) = hits (p ^ k) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [arrange, put_hits hp, ih, hits]

theorem hits_zero {d : ℕ} {l : List ℕ} (h : ∀ x ∈ l, ¬ d ∣ x) : hits d l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [hits, ite_eq_right (h a List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Divisibility chains with dominated prime power counts divide entrywise. -/
theorem chain_product {l r : List ℕ} (hl : l.Pairwise (fun x y => y ∣ x))
    (hr : r.Pairwise (fun x y => y ∣ x)) (he : l.length = r.length)
    (hh : ∀ p k : ℕ, p.Prime → hits (p ^ k) r ≤ hits (p ^ k) l) :
    (residual l r).prod * r.prod = l.prod := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => simp at he
  | cons a l ih =>
    cases r with
    | nil => simp at he
    | cons b r =>
      rw [List.pairwise_cons] at hl hr
      have hd : ∀ p k : ℕ, p.Prime → p ^ k ∣ b → p ^ k ∣ a := by
        intro p k hp hb
        by_contra ha
        have h := hh p k hp
        rw [hits, hits, ite_eq_left hb, ite_eq_right ha,
          hits_zero (fun x hx hx' => ha (hx'.trans (hl.1 x hx)))] at h
        omega
      have hba : b ∣ a := (Nat.dvd_iff_prime_pow_dvd_dvd a b).2 hd
      have ht : (residual l r).prod * r.prod = l.prod := by
        apply ih hl.2 hr.2 (Nat.succ.inj he)
        intro p k hp
        by_cases hb : p ^ k ∣ b
        · have h := hh p k hp
          rw [hits, hits, ite_eq_left hb, ite_eq_left (hd p k hp hb)] at h
          omega
        · rw [hits_zero (fun x hx hx' => hb (hx'.trans (hr.1 x hx)))]
          exact Nat.zero_le _
      rw [residual, List.prod_cons, List.prod_cons, List.prod_cons,
        mul_mul_mul_comm, Nat.div_mul_cancel hba, ht]

theorem chain_quotient (l r : List ℕ) (hl : 0 < l.prod) (hr : 0 < r.prod)
    (he : l.length = r.length) (hh : ∀ d : ℕ, 0 < d → hits d r ≤ hits d l) :
    (residual (arrange l) (arrange r)).prod * r.prod = l.prod := by
  -- Positivity is part of the interface; the argument also covers zero entries.
  have _ := hl
  have _ := hr
  have h := chain_product (arrange_chain l) (arrange_chain r)
    (by rw [arrange_length, arrange_length, he])
    (fun p k hp => by
      rw [arrange_hits hp, arrange_hits hp]
      exact hh _ (pow_pos hp.pos k))
  rwa [arrange_product, arrange_product] at h

end CombModel

#print axioms CombModel.put_product
#print axioms CombModel.arrange_product
#print axioms CombModel.put_length
#print axioms CombModel.arrange_length
#print axioms CombModel.put_dvd
#print axioms CombModel.put_chain
#print axioms CombModel.arrange_chain
#print axioms CombModel.power_lcm
#print axioms CombModel.put_hits
#print axioms CombModel.arrange_hits
#print axioms CombModel.hits_zero
#print axioms CombModel.chain_product
#print axioms CombModel.chain_quotient
