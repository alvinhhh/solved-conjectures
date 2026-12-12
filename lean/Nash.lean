import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Utility uniqueness for the fractional Nash core, Goel–Jiang–Zhou §6.
We allow arbitrary nonnegative linear valuations and a positive real budget.
The comparator in Definition 3 has no upper bounds on individual coordinates. -/
noncomputable section
namespace Nash
open Finset Filter Topology Real
variable {V C : Type} [Fintype V] [Fintype C]

def value (a : V → C → ℝ) (x : C → ℝ) (i : V) := ∑ j, a i j * x j

def weighted (a : V → C → ℝ) (w x : C → ℝ) (i : V) := ∑ j, a i j * w j * x j

/-- Definition 3. The domain of finite log welfare is the positive-utility domain.
Points outside it have objective minus infinity. -/
structure Core (a : V → C → ℝ) (k : ℝ) (w x : C → ℝ) : Prop where
  wpos : ∀ j, 0 < w j
  wle : ∀ j, w j ≤ 1
  xnn : ∀ j, 0 ≤ x j
  xle : ∀ j, x j ≤ 1
  size : ∑ j, x j ≤ k
  coupled : ∀ j, w j < 1 → x j = 1
  pos : ∀ i, 0 < weighted a w x i
  best : ∀ z : C → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j ≤ k →
    (∀ i, 0 < weighted a w z i) →
    ∑ i, log (weighted a w z i) ≤ ∑ i, log (weighted a w x i)

variable {a : V → C → ℝ} {k : ℝ} {w x r y : C → ℝ}

def price (a : V → C → ℝ) (w x : C → ℝ) (i : V) (j : C) :=
  a i j * w j / weighted a w x i

def quota (V : Type) [Fintype V] (k : ℝ) := (Fintype.card V : ℝ) / k

lemma Core.row (h : Core a k w x) (i : V) :
    ∑ j, price a w x i j * x j = 1 := by
  simp only [price, div_eq_mul_inv, mul_right_comm (a i _ * w _) (weighted a w x i)⁻¹,
    ← Finset.sum_mul]
  exact mul_inv_cancel₀ (h.pos i).ne'

lemma Core.bound (h : Core a k w x) (ha : ∀ i j, 0 ≤ a i j) (hk : 0 < k) (j : C) :
    ∑ i, price a w x i j ≤ quota V k := by
  classical
  let u := weighted a w x
  let v := fun i => a i j * w j * k
  let f := fun t : ℝ => ∑ i, log ((1-t) * u i + t * v i)
  have hd : HasDerivAt f (∑ i, (price a w x i j * k - 1)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have hu : 0 < u i := h.pos i
    have ht := (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ))).mul_const
      (u i)).add ((hasDerivAt_id' (0:ℝ)).mul_const (v i))
    have hl := ht.log (by simp [hu.ne'])
    simp only [Pi.add_apply, Pi.sub_apply, zero_sub, sub_zero, zero_mul, one_mul, add_zero, neg_mul] at hl
    convert hl using 1
    change (a i j * w j / u i * k - 1) = (-u i + a i j * w j * k) / u i
    field_simp
    ring
  have hm : ∀ t : ℝ, 0 < t → t < 1 → f t ≤ f 0 := by
    intro t ht ht'
    let z := fun c => (1-t)*x c + if c = j then t*k else 0
    have hz : ∀ c, 0 ≤ z c := by
      intro c
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) (h.xnn c))
        (by split <;> [exact (mul_pos ht hk).le; exact le_rfl])
    have hs : ∑ c, z c ≤ k := by
      simp only [z, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
      nlinarith [mul_le_mul_of_nonneg_left h.size (sub_nonneg.mpr ht'.le)]
    have he (i : V) : weighted a w z i = (1-t) * u i + t * v i := by
      simp only [weighted, z, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq',
        mem_univ, ite_true]
      unfold u weighted v
      rw [mul_sum, ← mul_assoc]
      congr 1
      · apply sum_congr rfl
        intros
        ring
      · ring
    have hp (i : V) : 0 < weighted a w z i := by
      rw [he]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (h.pos i))
        (mul_nonneg ht.le (mul_nonneg (mul_nonneg (ha i j) (h.wpos j).le) hk.le))
    simpa only [f, zero_mul, add_zero, sub_zero, one_mul, he, u] using h.best z hz hs hp
  have hn : ∑ i, (price a w x i j * k - 1) ≤ 0 := by
    apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    simp only [smul_eq_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht.1).le (sub_nonpos.mpr (hm t ht.1 ht.2))
  rw [sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hn
  exact (le_div_iff₀ hk).mpr (sub_nonpos.mp hn)

lemma Core.column (h : Core a k w x) (ha : ∀ i j, 0 ≤ a i j) (hk : 0 < k) (j : C) :
    ∑ i, price a w x i j * x j = quota V k * x j := by
  have hn (c : C) (_ : c ∈ (univ : Finset C)) :
      0 ≤ quota V k * x c - ∑ i, price a w x i c * x c := by
    rw [← sum_mul]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (h.bound ha hk c) (h.xnn c))
  have hq : 0 ≤ quota V k := div_nonneg (Nat.cast_nonneg _) hk.le
  have ht : ∑ c, (quota V k * x c - ∑ i, price a w x i c * x c) = 0 := by
    refine le_antisymm ?_ (sum_nonneg hn)
    rw [sum_sub_distrib, ← mul_sum, sum_comm]
    simp only [h.row, sum_const, card_univ, nsmul_eq_mul, mul_one]
    apply sub_nonpos.mpr
    exact (mul_le_mul_of_nonneg_left h.size hq).trans_eq (div_mul_cancel₀ _ hk.ne')
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp ht j (mem_univ _))).symm


/-- The columnwise relative entropy comparison, including its equality condition. -/
lemma compare_atom {p q b t : ℝ} (ht : 0 ≤ t)
    (hp : p = 0 ∧ q = 0 ∨ 0 < p ∧ 0 < q ∧ b = log p - log q) :
    0 ≤ p*t*b - (p*t-q*t) ∧ (p*t*b - (p*t-q*t) = 0 → p*t = q*t) := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨hp,hq,rfl⟩
  · simp
  by_cases hh : p = q
  · simp [hh]
  rcases ht.eq_or_lt with ht|ht
  · simp [← ht]
  have hl := Real.log_lt_sub_one_of_pos (div_pos hq hp)
    (show q/p ≠ 1 by exact fun e => hh ((div_eq_one_iff_eq hp.ne').mp e).symm)
  rw [Real.log_div hq.ne' hp.ne'] at hl
  have hh' := (lt_sub_iff_add_lt.mp hl)
  have hs := (lt_div_iff₀ hp).mp hh'
  have hl' : 0 < p*t*(log p-log q) - (p*t-q*t) := by
    linarith only [mul_lt_mul_of_pos_right hs ht]
  exact ⟨hl'.le, fun e => (hl'.ne' e).elim⟩

def gap (a : V → C → ℝ) (w x r y : C → ℝ) (j : C) :=
  ∑ i, price a w x i j * x j *
    ((log (w j) - log (r j)) + (log (weighted a r y i) - log (weighted a w x i)))

lemma Core.gap_control (h : Core a k w x) (h' : Core a k r y)
    (ha : ∀ i j, 0 ≤ a i j) (hk : 0 < k) (j : C) :
    0 ≤ gap a w x r y j ∧ (gap a w x r y j = 0 →
      ∀ i, price a w x i j * x j = price a r y i j * x j) := by
  let P := fun i => price a w x i j
  let Q := fun i => price a r y i j
  let b := fun i => (log (w j) - log (r j)) + (log (weighted a r y i) - log (weighted a w x i))
  let F := fun i => P i*x j*b i - (P i*x j-Q i*x j)
  have hf (i : V) : 0 ≤ F i ∧ (F i = 0 → P i*x j = Q i*x j) := by
    apply compare_atom (h.xnn j)
    rcases (ha i j).eq_or_lt with hij|hij
    · left
      simp [P, Q, price, ← hij]
    right
    refine ⟨div_pos (mul_pos hij (h.wpos j)) (h.pos i),
            div_pos (mul_pos hij (h'.wpos j)) (h'.pos i), ?_⟩
    unfold b P Q price
    rw [log_div (mul_pos hij (h.wpos j)).ne' (h.pos i).ne',
        log_div (mul_pos hij (h'.wpos j)).ne' (h'.pos i).ne',
        log_mul hij.ne' (h.wpos j).ne', log_mul hij.ne' (h'.wpos j).ne']
    ring
  have hn (i : V) (_ : i ∈ (univ : Finset V)) : 0 ≤ F i := (hf i).1
  have ht : ∑ i, F i ≤ gap a w x r y j := by
    unfold F
    rw [sum_sub_distrib, sum_sub_distrib]
    apply sub_le_self
    apply sub_nonneg.mpr
    unfold P Q
    rw [h.column ha hk j, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (h'.bound ha hk j) (h.xnn j)
  refine ⟨(sum_nonneg hn).trans ht, fun e i => (hf i).2 ?_⟩
  exact (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm (ht.trans_eq e) (sum_nonneg hn)) i (mem_univ _)

lemma Core.gap_sum (h : Core a k w x) (ha : ∀ i j, 0 ≤ a i j) (hk : 0 < k) (r y : C → ℝ) :
    ∑ j, gap a w x r y j =
      quota V k * ∑ j, x j * (log (w j) - log (r j)) +
        ∑ i, (log (weighted a r y i) - log (weighted a w x i)) := by
  unfold gap
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, h.column ha hk j, mul_assoc]
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul, h.row, one_mul]

lemma Core.discount (h : Core a k w x) (h' : Core a k r y) (j : C) :
    0 ≤ (y j - x j) * log (w j) ∧
    ((y j - x j) * log (w j) = 0 → x j ≠ y j → w j = 1) := by
  rcases (h.wle j).eq_or_lt with hj|hj
  · simp [hj]
  have hlog := Real.log_neg (h.wpos j) hj
  refine ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((h'.xle j).trans_eq
    (h.coupled j hj).symm)) hlog.le, ?_⟩
  intro hz hne
  exact (hne (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hlog.ne)).symm).elim

lemma Core.transport [Nonempty V] (h : Core a k w x) (h' : Core a k r y)
    (ha : ∀ i j, 0 ≤ a i j) (hk : 0 < k) (j : C) :
    (∀ i, price a w x i j * x j = price a r y i j * x j) ∧ (x j ≠ y j → w j = 1) := by
  have hq : 0 < quota V k := div_pos (Nat.cast_pos.mpr Fintype.card_pos) hk
  let f := fun c => gap a w x r y c
  let g := fun c => gap a r y w x c
  let d := fun c => (y c - x c) * log (w c)
  let e := fun c => (x c - y c) * log (r c)
  have hf (c : C) : 0 ≤ f c := (h.gap_control h' ha hk c).1
  have hg (c : C) : 0 ≤ g c := (h'.gap_control h ha hk c).1
  have hd (c : C) : 0 ≤ d c := (h.discount h' c).1
  have he (c : C) : 0 ≤ e c := (h'.discount h c).1
  have hn (c : C) (_ : c ∈ (univ : Finset C)) :
      0 ≤ (f c + g c) + quota V k * (d c + e c) :=
    add_nonneg (add_nonneg (hf c) (hg c)) (mul_nonneg hq.le (add_nonneg (hd c) (he c)))
  have ht : ∑ c, ((f c + g c) + quota V k * (d c + e c)) = 0 := by
    unfold f g d e
    rw [sum_add_distrib, sum_add_distrib, h.gap_sum ha hk, h'.gap_sum ha hk, ← mul_sum]
    simp only [sub_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  have hc := (sum_eq_zero_iff_of_nonneg hn).mp ht j (mem_univ _)
  have hp : 0 ≤ quota V k * (d j + e j) := mul_nonneg hq.le (add_nonneg (hd j) (he j))
  have h0 : f j = 0 := by linarith only [hc, hf j, hg j, hp]
  have h1 : quota V k * (d j + e j) = 0 := by linarith only [hc, hf j, hg j, hp]
  have h2 := (mul_eq_zero.mp h1).resolve_left hq.ne'
  exact ⟨(h.gap_control h' ha hk j).2 h0, (h.discount h' j).2
    (by change d j = 0; linarith only [hd j, he j, h2])⟩

theorem Core.unique [Nonempty V] (h : Core a k w x) (h' : Core a k r y)
    (ha : ∀ i j, 0 ≤ a i j) (hk : 0 < k) (i : V) :
    value a x i = value a y i := by
  have hz : ∑ j, (price a w x i j * x j - price a w x i j * y j) = 0 := by
    rw [sum_sub_distrib, h.row]
    apply sub_eq_zero.mpr
    refine (h'.row i).symm.trans ?_
    exact sum_congr rfl fun j _ => (h'.transport h ha hk j).1 i
  have he (j : C) :
      price a w x i j * x j - price a w x i j * y j =
        (a i j * x j - a i j * y j) * (weighted a w x i)⁻¹ := by
    by_cases hh : x j = y j
    · simp [hh]
    unfold price
    rw [(h.transport h' ha hk j).2 hh, div_eq_mul_inv]
    ring
  simp only [he, ← sum_mul, sum_sub_distrib] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (inv_ne_zero (h.pos i).ne'))

/-- Approval ballots and the log-zero convention of Definition 3. The comparator
has a bottom objective exactly when some weighted utility vanishes. -/
def approval [DecidableEq C] (A : V → Finset C) (i : V) (j : C) : ℝ :=
  if j ∈ A i then 1 else 0

variable [DecidableEq C]
def FractionalNashCore (A : V → Finset C) (K : ℝ) (w x : C → ℝ) : Prop :=
  (∀ j, 0 < w j ∧ w j ≤ 1) ∧ (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
  (∑ j, x j ≤ K) ∧ (∀ j, w j < 1 → x j = 1) ∧
  ∀ z : C → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j ≤ K →
    (∀ i, 0 < ∑ j ∈ A i, w j * z j) →
    (∀ i, 0 < ∑ j ∈ A i, w j * x j) ∧
    ∑ i, log (∑ j ∈ A i, w j * z j) ≤ ∑ i, log (∑ j ∈ A i, w j * x j)

omit [Fintype V] in
lemma weighted_approval (A : V → Finset C) (s t : C → ℝ) (i : V) :
    weighted (approval A) s t i = ∑ j ∈ A i, s j * t j := by
  simp [weighted, approval, ite_mul]

lemma asCore [Nonempty V] {A : V → Finset C} {K : ℝ}
    (hA : ∀ i, (A i).Nonempty) (hK : 0 < K) (h : FractionalNashCore A K w x) :
    Core (approval A) K w x := by
  rcases h with ⟨hw, hx, hs, hc, ho⟩
  refine ⟨fun j => (hw j).1, fun j => (hw j).2, fun j => (hx j).1, fun j => (hx j).2,
    hs, hc, ?_, ?_⟩
  · have hC : Nonempty C := (hA (Classical.arbitrary V)).to_subtype
      |>.map Subtype.val
    have hn : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let z := fun _ : C => K / (Fintype.card C : ℝ)
    have hp (j : C) : 0 < z j := div_pos hK hn
    have hsz : ∑ j, z j ≤ K := by
      simp only [z, sum_const, card_univ, nsmul_eq_mul]
      exact le_of_eq (mul_div_cancel₀ _ hn.ne')
    have hv (i : V) : 0 < ∑ j ∈ A i, w j * z j :=
      sum_pos (fun j _ => mul_pos (hw j).1 (hp j)) (hA i)
    simpa only [weighted_approval] using (ho z (fun j => (hp j).le) hsz hv).1
  · intro z hz hsz hv
    simp only [weighted_approval] at hv ⊢
    exact (ho z hz hsz hv).2

/-- Goel, Jiang and Zhou, Section 6, uniqueness of *unweighted* voter utility. -/
theorem utility_unique_pos [Nonempty V] {A : V → Finset C} {K : ℝ}
    (hA : ∀ i, (A i).Nonempty) (hK : 0 < K)
    (h : FractionalNashCore A K w x) (h' : FractionalNashCore A K r y) (i : V) :
    ∑ j ∈ A i, x j = ∑ j ∈ A i, y j := by
  have ha (v : V) (j : C) : 0 ≤ approval A v j := by
    unfold approval
    split <;> simp
  simpa [value, approval, ite_mul, ← sum_filter] using
    (asCore hA hK h).unique (asCore hA hK h') ha hK i

/-- The zero budget forces the zero allocation. The presence of a voter
in the conclusion is enough for the positive budget argument. -/
theorem utility_unique {A : V → Finset C} {K : ℝ}
    (hA : ∀ i, (A i).Nonempty)
    (h : FractionalNashCore A K w x) (h' : FractionalNashCore A K r y) (i : V) :
    ∑ j ∈ A i, x j = ∑ j ∈ A i, y j := by
  let _ : Nonempty V := ⟨i⟩
  rcases lt_or_ge 0 K with hK | hK
  · exact utility_unique_pos hA hK h h' i
  have zero_alloc {z : C → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (hs : ∑ j, z j ≤ K)
      (j : C) : z j = 0 :=
    le_antisymm ((Finset.single_le_sum (f := z) (fun k _ => (hz k).1)
      (Finset.mem_univ j)).trans (hs.trans hK)) (hz j).1
  exact Finset.sum_congr rfl fun j _ =>
    (zero_alloc h.2.1 h.2.2.1 j).trans (zero_alloc h'.2.1 h'.2.2.1 j).symm

end Nash

namespace Nash
open Finset Real
/-- Restatement using a bottom-valued objective. -/
noncomputable def welfare {V C : Type} [Fintype V] (A : V → Finset C) (w z : C → ℝ) :
    WithBot ℝ := by
  classical
  exact if ∀ i, 0 < ∑ j ∈ A i, w j * z j then
    ↑(∑ i, log (∑ j ∈ A i, w j * z j)) else ⊥

theorem utility_unique_withBot {V C : Type} [Fintype V] [Fintype C] (A : V → Finset C)
    (hA : ∀ i, (A i).Nonempty) (K : ℝ)
    (w x r y : C → ℝ)
    (hw : ∀ j, 0 < w j ∧ w j ≤ 1) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hr : ∀ j, 0 < r j ∧ r j ≤ 1) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1)
    (hs : ∑ j, x j ≤ K) (hs' : ∑ j, y j ≤ K)
    (hc : ∀ j, w j < 1 → x j = 1) (hc' : ∀ j, r j < 1 → y j = 1)
    (ho : ∀ z, (∀ j, 0 ≤ z j) → ∑ j, z j ≤ K → welfare A w z ≤ welfare A w x)
    (ho' : ∀ z, (∀ j, 0 ≤ z j) → ∑ j, z j ≤ K → welfare A r z ≤ welfare A r y)
    (i : V) : ∑ j ∈ A i, x j = ∑ j ∈ A i, y j := by
  classical
  have pass (p u : C → ℝ)
      (hop : ∀ z, (∀ j, 0 ≤ z j) → ∑ j, z j ≤ K → welfare A p z ≤ welfare A p u)
      (z : C → ℝ) (hz : ∀ j, 0 ≤ z j) (sz : ∑ j, z j ≤ K)
      (pz : ∀ v, 0 < ∑ j ∈ A v, p j * z j) :
      (∀ v, 0 < ∑ j ∈ A v, p j * u j) ∧
      ∑ v, log (∑ j ∈ A v, p j * z j) ≤ ∑ v, log (∑ j ∈ A v, p j * u j) := by
    have hh := hop z hz sz
    by_cases hu : ∀ v, 0 < ∑ j ∈ A v, p j * u j
    · unfold welfare at hh
      rw [ite_eq_left pz, ite_eq_left hu] at hh
      exact ⟨hu, WithBot.coe_le_coe.mp hh⟩
    · unfold welfare at hh
      rw [ite_eq_left pz, ite_eq_right hu] at hh
      exact (WithBot.not_coe_le_bot _ hh).elim
  exact Nash.utility_unique hA ⟨hw, hx, hs, hc, pass w x ho⟩
    ⟨hr, hy, hs', hc', pass r y ho'⟩ i
end Nash

#print axioms Nash.Core.bound
#print axioms Nash.Core.column
#print axioms Nash.Core.unique
#print axioms Nash.asCore
#print axioms Nash.utility_unique
#print axioms Nash.utility_unique_withBot
