import SharpMerge

/-! Completing a partial period has a uniform multiplicative benefit.
The same estimate applies when an intermediate productive kernel is inserted. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G]
variable {A B : Set G} {H L K T V : AddSubgroup G} {u : Tail G} {m : ℕ}

structure Upgrade (m x y : ℕ) : Prop where
  le : m * x ≤ y
  power : ∃ c d e : ℕ, 2 ≤ c ∧ 2 ≤ d ∧ 0 < e ∧ y = x * c ^ ((d-1)*e)

theorem Upgrade.dvd {x y : ℕ} (g : Upgrade m x y) : x ∣ y := by
  obtain ⟨c,d,e,_,_,_,h⟩ := g.power
  exact ⟨_,h⟩

theorem Upgrade.scale {x y : ℕ} (g : Upgrade m x y) (a : ℕ) :
    Upgrade m (a*x) (a*y) := by
  obtain ⟨c,d,e,hc,hd,he,h⟩ := g.power
  refine ⟨?_,c,d,e,hc,hd,he,?_⟩
  · rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left a g.le
  · rw [h,Nat.mul_assoc]

theorem power_change {c d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    c ^ (d*e-1) = c ^ (e-1) * c ^ ((d-1)*e) := by
  rw [← pow_add]
  have h : (d-1)*e + e = d*e := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  exact congrArg (fun i : ℕ => c ^ i) (by omega)

theorem factor_gain (spacing : Spacing G m) (lt : L < T) (lk : L < K)
    (p : T ≤ phase L A) (inj : Thin L K A) (h : Cover K A B) :
    Upgrade m (factor K (K ⊔ T) A) (factor L T A) := by
  obtain ⟨a,ha,_⟩ := h.covers 0
  have e := square_inf ⟨a,ha⟩ lt.le lk.le p inj
  have hs := h.project le_sup_left (square_phase lk.le p)
  have c := index_strict lt
  have d := index_strict lk
  rw [factor_index,factor_index,square_index e,square_scale lt.le lk.le p inj h]
  refine ⟨?_,_,_,_,c,d,size_pos hs,power_change (by omega) (size_pos hs)⟩
  apply le_trans (Nat.mul_le_mul_right _ (spacing _ _ _ lk lt e))
  exact loss_power (by omega) (by omega) (size_pos hs)

theorem exchange_step (spacing : Spacing G m) (z : Spans A) (hl : H ≤ L)
    (lt : L < T) (p : T ≤ phase H A) (lk : L < K)
    (inj : Thin L K A) (full : V = phase K A) (v : Valid A V u) :
    ∃ w, Valid A T w ∧ Expands L ((K,V)::u) T w ∧
      Upgrade m (factor H L A * weight A ((K,V)::u)) (factor H T A * weight A w) := by
  have p' : T ≤ phase L A := p.trans (phase_mono A hl)
  have e := square_inf z.nonempty lt.le lk.le p' inj
  have f := square_phase lk.le p'
  have sv : K ⊔ T ≤ V := f.trans full.ge
  have kv : K ≤ V := le_sup_left.trans sv
  have q : V ≤ phase (K ⊔ T) A := full.le.trans (phase_mono A le_sup_left)
  obtain ⟨D,hD⟩ := v.nonempty z.nonempty
  obtain ⟨B,hB,_⟩ := (reach_period kv full.le).lifts D hD
  have gain := factor_gain spacing lt lk p' inj hB
  have isq := square_thin lt.le lk.le p' inj
  have hT := (hB.project le_sup_left f).restrict le_sup_right isq
  obtain ⟨w,vw,ew,keep⟩ := merge_step z (square_strict lk e) sv isq q v
  refine ⟨w,vw,?_,?_⟩
  · intro B h
    rw [Keeps] at h
    exact keep B (swap_test lt.le h.1) h.2
  rw [ew,weight,factor_split hl lt.le p hT,
      factor_split le_sup_left sv full.le hD]
  have g := gain.scale (factor H L A * (factor (K ⊔ T) V A * weight A u))
  convert g using 1 <;> ac_rfl

def Essential (A : Set G) (H K : AddSubgroup G) : Prop :=
  ∀ L, H < L → L < K → L < phase L A → False

theorem insert_step (spacing : Spacing G m) (z : Spans A)
    (inj : Thin L K A) (full : V = phase K A) (v : Valid A V u)
    (ll : L < H) (hk : H < K) (p : H < phase H A) :
    ∃ w, Valid A L w ∧ Expands L ((K,V)::u) L w ∧
      Upgrade m (weight A ((K,V)::u)) (weight A w) := by
  have small : Thin L H A := fun a ha b hb e => inj a ha b hb (hk.le e)
  obtain ⟨w,vw,keep,ew⟩ := exchange_step spacing z le_rfl p le_rfl hk (inj.rebase ll.le) full v
  rw [factor_diag,one_mul] at ew
  refine ⟨(H,phase H A)::w,?_,?_,?_⟩
  · rw [Valid]
    exact ⟨ll,p,small,le_rfl,vw⟩
  · intro B h
    rw [Keeps] at h ⊢
    obtain ⟨e,f⟩ := split_test ll.le hk.le h.1
    exact ⟨e,keep B ⟨f,h.2⟩⟩
  · exact ew


end SharpSeries
