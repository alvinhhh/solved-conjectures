import SharpScale

/-! Moving an injection past a full period step strictly increases the
retained count. The loss is bounded by a function of the two indices. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G]
variable {H K T : AddSubgroup G} {A B : Set G} {m : ℕ}

def Spacing (G : Type) [AddCommGroup G] (m : ℕ) : Prop :=
  ∀ H K T : AddSubgroup G, H < K → H < T → K ⊓ T = H →
    m ≤ H.relIndex T ^ (H.relIndex K - 1)

theorem spacing_two (G : Type) [AddCommGroup G] [Finite G] : Spacing G 2 := by
  intro H K T hk ht _
  have c := index_strict ht
  have d := index_strict hk
  have he : 1 ≤ H.relIndex K - 1 := by omega
  exact le_trans (show 2 ≤ H.relIndex T ^ 1 by simpa only [pow_one] using c)
    (Nat.pow_le_pow_right (by omega) he)

theorem loss_power {c d s : ℕ} (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) :
    c ^ (d-1) * c ^ (s-1) ≤ c ^ (d*s-1) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right hc
  have h := Nat.mul_le_mul_left (d-1) hs
  have e : (d-1)*s + s = d*s := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  rw [Nat.mul_one] at h
  omega

theorem square_loss (spacing : Spacing G m) (ht : H < T) (hk : H < K)
    (p : T ≤ phase H A) (inj : Thin H K A) (h : Cover K A B) :
    m * count K A ≤ count H A := by
  obtain ⟨a,ha,_⟩ := h.covers 0
  have e := square_inf ⟨a,ha⟩ ht.le hk.le p inj
  have hs := h.project le_sup_left (square_phase hk.le p)
  have c := index_strict ht
  have d := index_strict hk
  have f : m * factor K (K ⊔ T) A ≤ factor H T A := by
    rw [factor_index,factor_index,square_index e,square_scale ht.le hk.le p inj h]
    apply le_trans (Nat.mul_le_mul_right _ (spacing _ _ _ hk ht e))
    exact loss_power (by omega) (by omega) (size_pos hs)
  have small := count_ge le_sup_right (square_thin ht.le hk.le p inj)
  rw [period_count le_sup_left (square_phase hk.le p),period_count ht.le p,← Nat.mul_assoc]
  exact Nat.mul_le_mul f small

theorem partial_loss (spacing : Spacing G m) (ht : H < T) (p : T ≤ phase H A)
    (ha : A.Nonempty) {t : Tail G} (h : Valid A H t) :
    m * weight A t ≤ count H A := by
  cases t with
  | nil =>
    rw [Valid] at h
    exact (ht.not_ge (h.symm ▸ le_top)).elim
  | cons a t =>
    obtain ⟨K,L⟩ := a
    rw [Valid] at h
    obtain ⟨hk,kl,inj,q,u⟩ := h
    obtain ⟨D,hD⟩ := u.nonempty ha
    obtain ⟨B,hB,_⟩ := (reach_period kl.le q).lifts D hD
    apply le_trans _ (square_loss spacing ht hk p inj hB)
    rw [weight,period_count kl.le q]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (u.le ha))


end SharpSeries
