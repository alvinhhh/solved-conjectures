import PowersCore
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

variable {V H : ℝ → ℝ}

private theorem step {g : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (cont : ContinuousWithinAt g (Ici b) b) (hg : g a < g b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ t, a ≤ t ∧ t < b ∧ g t < g (t+h) := by
  obtain ⟨u, bu, yes⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    (cont (isOpen_Ioi.mem_nhds hg))
  change b < u at bu
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr bu))] with h hp small
  change 0 < h at hp
  change h < u-b at small
  let n := ⌈(b-a)/h⌉₊
  have lt : (n : ℝ) < (b-a)/h + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ab.le) hp.le)
  have ge : (b-a)/h ≤ n := Nat.le_ceil _
  have lo := (div_le_iff₀ hp).mp ge
  have hi := (lt_div_iff₀ hp).mp (show (n:ℝ) - 1 < (b-a)/h by linarith)
  have gb : g a < g (a+n*h) := yes (show a+n*h ∈ Ico b u from ⟨by linarith, by linarith⟩)
  by_contra! no
  have aux (k : ℕ) (hk : k ≤ n) : g (a+k*h) ≤ g a := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have v := mul_le_mul_of_nonneg_right hk' hp.le
      have k0 : 0 ≤ (k:ℝ)*h := by positivity
      have k1 : a + k*h < b := by linarith
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (no _ (by linarith) k1).trans (ih (Nat.le_of_succ_le hk))
  exact gb.not_ge (aux n le_rfl)

private theorem rise {a b k : ℝ} (hv : StrictMono V) (cv : Continuous V)
    (ch : ∀ x, ContinuousWithinAt H (Ici x) x)
    (ab : a < b) (hk : k < chord V H a b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ t, a ≤ t ∧ t < b ∧ k < chord V H t (t+h) := by
  have f := (lt_div_iff₀ (sub_pos.mpr (hv ab))).mp hk
  have g : H a - k*V a < H b - k*V b := by linarith
  have c : ContinuousWithinAt (fun t => H t - k*V t) (Ici b) b :=
    (ch _).sub (continuousWithinAt_const.mul cv.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin, step ab c g] with h hp q
  change 0 < h at hp
  obtain ⟨t, ta, tb, v⟩ := q
  exact ⟨t, ta, tb, (lt_div_iff₀ (sub_pos.mpr (hv (lt_add_of_pos_right t hp)))).mpr
    (by linarith)⟩

private theorem drop {a b k : ℝ} (hv : StrictMono V) (cv : Continuous V)
    (ch : ∀ x, ContinuousWithinAt H (Ici x) x)
    (ab : a < b) (hk : chord V H a b < k) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ t, a ≤ t ∧ t < b ∧ chord V H t (t+h) < k := by
  have f := (div_lt_iff₀ (sub_pos.mpr (hv ab))).mp hk
  have g : k*V a - H a < k*V b - H b := by linarith
  have c : ContinuousWithinAt (fun t => k*V t - H t) (Ici b) b :=
    (continuousWithinAt_const.mul cv.continuousWithinAt).sub (ch _)
  filter_upwards [self_mem_nhdsWithin, step ab c g] with h hp q
  change 0 < h at hp
  obtain ⟨t, ta, tb, v⟩ := q
  exact ⟨t, ta, tb, (div_lt_iff₀ (sub_pos.mpr (hv (lt_add_of_pos_right t hp)))).mpr
    (by linarith)⟩

/-- Two ordered turns in opposite directions are impossible. -/
theorem no_turns (hv : StrictMono V) (cv : Continuous V)
    (ch : ∀ x, ContinuousWithinAt H (Ici x) x)
    (hs : ∀ h : ℝ, 0 < h → NoDip (fun t => chord V H t (t+h)))
    {a b c d e f : ℝ} (ab : a < b) (bc : b < c) (cd : c ≤ d)
    (de : d < e) (ef : e < f) (down : chord V H b c < chord V H a b) :
    chord V H e f ≤ chord V H d e := by
  by_contra! up
  obtain ⟨k, b₁, b₂⟩ := exists_between down
  obtain ⟨l, e₁, e₂⟩ := exists_between up
  obtain ⟨h, hp, ⟨x, _, xb, hx⟩, ⟨y, by', yc, hy⟩,
      ⟨z, dz, ze, hz⟩, ⟨w, ew, _, hw⟩⟩ :=
    ((show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin).and
     ((rise hv cv ch ab b₂).and ((drop hv cv ch bc b₁).and
       ((drop hv cv ch de e₁).and (rise hv cv ch ef e₂))))).exists
  have xy := xb.trans_le by'
  have yz := (yc.trans_le cd).trans_le dz
  have zw := ze.trans_le ew
  have v := (hs h hp x y z xy yz).resolve_left (not_le.mpr (hy.trans hx))
  exact (hz.trans hw).not_ge ((hs h hp x z w (xy.trans yz) zw).resolve_left
    (not_le.mpr (v.trans_lt (hy.trans hx))))


end PowerLaw

#print axioms PowerLaw.no_turns
