import PowerEnvelope
import PowerProfile
import PowerUnary
import Mathlib.Analysis.Real.Sqrt

/-! A certificate for the sharp upper bound. The rank, disappearance and
decomposition hypotheses describe the graph input. No bound on the number
of powers or on the total charge appears among those hypotheses. -/
namespace RationalPower.Balance

variable {α : Type*} [DecidableEq α]

def Certificate (w : ℕ → α) (n : ℕ) (φ : ℝ) : Prop :=
  ∃ (ts : List (Template α)) (H A D : ℕ),
    Covers w n ts ∧
    (∀ z ∈ ts.map Prod.fst, 0 < z.1 ∧ z.2 ≤ n) ∧
    H ≤ n ∧ A + D = n + 1 ∧ D = (Fac w n H).card ∧
    (∀ j ∈ Finset.Ico 0 H, 1 ≤ slope w n j) ∧
    (∀ j ∈ Finset.Ico 0 (n+1), active (ts.map Prod.fst) j ≤ 1 + slope w n j) ∧
    (∀ i ∈ Finset.Ico H (n+1), slope w n i < 0 →
      ∀ j ∈ Finset.Ico i (n+1), active (ts.map Prod.fst) j = 0) ∧
    (3 * D < n + 1 →
      Schedule φ (slope w n) (bill (ts.map Prod.fst) charge) H ∧
      Ending H (n+1) A D (bill (ts.map Prod.fst) charge))

theorem unary_certificate (a : α) (n : ℕ) (hn : 3 ≤ n) (φ : ℝ) :
    Certificate (fun _ => a) n φ := by
  obtain ⟨hc,hk,hz,hd,hs,he⟩ := unary_data a n hn φ
  refine ⟨[((1,n),fun _ => a)],0,n,1,hc,?_,Nat.zero_le n,rfl,hd.symm,?_,hk,hz,
    fun _ => ⟨hs _,he⟩⟩
  · simp
  · simp

theorem conditional_upper (w : ℕ → α) (n : ℕ)
    (h : Certificate w n ((1 + Real.sqrt 5) / 2)) :
    (rp w n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) / 14 * ((n : ℝ) + 1)^2 +
      ((n : ℝ) - (Fac w n 1).card) / 2 := by
  let φ := (1 + Real.sqrt 5) / 2
  have h₀ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h₁ := Real.sqrt_nonneg 5
  have he : φ^2 = φ+1 := by unfold φ; linarith only [h₀]
  have hp : 1 < φ := by unfold φ; nlinarith only [h₀,h₁]
  obtain ⟨ts,H,A,D,hcov,hps,hH,hN,hD,hb,hk,hzero,hs⟩ := h
  let ps := ts.map Prod.fst
  obtain ⟨ha,hd,hex,ht⟩ := profile w n H A D ps hH hN hD hb hk hzero
  have hm := envelope hp he ps (slope w n) hN ha hd hb hex
    (fun j hj => hk j (Finset.mem_Ico.mpr
      ⟨Nat.zero_le j, by have := (Finset.mem_Ico.mp hj).2; omega⟩)) ht hs
  have hact := active_total w n ps (fun z hz => (hps z hz).1) (by
    intro j hj
    have hle := hk j (Finset.mem_Ico.mpr ⟨Nat.zero_le j,(Finset.mem_Ico.mp hj).2⟩)
    rw [add_comm] at hle
    exact hle)
  have hbnd := slots_total (N := n+1) ps
    (fun z hz => (hps z hz).2.trans (Nat.le_succ n))
  have hcount : (rp w n : ℝ) ≤ ((ps.map (fun z => slots z.1 z.2)).sum : ℕ) :=
    Nat.cast_le.mpr (cover_card w n ts hcov)
  rw [Nat.cast_succ] at hm
  change _ ≤ φ / 14 * ((n : ℝ) + 1)^2 + _
  linarith only [hcount,hbnd,hm,hact]

end RationalPower.Balance
