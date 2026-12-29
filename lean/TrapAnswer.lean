import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TrapSupport
import TrapRoad
import TrapCenter

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} {g : V → V → Prop} {w : V → ℝ} {m c : ℝ}

theorem scale_mass (c : ℝ) (w : V → ℝ) (S : Finset V) :
    mass (fun i ↦ c * w i) S = c * mass w S := (mul_sum _ _ _).symm

variable [DecidableEq V]

theorem Lottery.scale (a : Lottery g w m) (hc : 0 ≤ c) :
    Lottery g (fun i ↦ c * w i) (c*m) := by
  obtain ⟨S,p,j,hp,one,win⟩ := a
  refine ⟨S,p,j,hp,one,fun t ↦ ⟨(win t).1,?_⟩⟩
  refine (mul_le_mul_of_nonneg_left (win t).2 hc).trans (le_of_eq ?_)
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [scale_mass]; ring

variable [Fintype V]

theorem Certificate.scale (a : Certificate g w) (hc : 0 ≤ c) :
    Certificate g (fun i ↦ c * w i) := by
  obtain ⟨b,hb,L,α,ha,one,cap⟩ := a
  refine ⟨c*b, mul_nonneg hc hb, L.scale hc,α,ha,one,?_⟩
  intro S j
  rw [scale_mass, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (cap S j) hc).trans (le_of_eq (by ring))

variable [Nonempty V]

theorem graph_certificate (sym : ∀ ⦃i j⦄, g i j → g j i)
    (hw : ∀ i, 0 ≤ w i) (all : Joined g univ) : Certificate g w := by
  let M := mass w univ
  have hm : 0 ≤ M := positive_mass hw _
  rcases hm.eq_or_lt with zero | pos
  · obtain ⟨x⟩ := ‹Nonempty V›
    refine ⟨0,le_rfl,zero_lottery hw all,
      (Raw.dot x).yields (hit (mem_univ x)) ?_⟩
    intro S _
    have s0 := le_antisymm ((mono_mass hw (subset_univ S)).trans zero.ge) (positive_mass hw S)
    rw [s0, zero_mul, mul_zero]
  let v : V → ℝ := fun i ↦ (1/M) * w i
  have hv (i) : 0 ≤ v i := mul_nonneg (one_div_pos.mpr pos).le (hw i)
  have tv : mass v univ = 1 := by
    unfold v
    rw [scale_mass]
    change (1/M) * M = 1
    field_simp
  have cv : Certificate g v := by
    by_cases yes : ∃ x, ∀ S, Joined g S → x ∉ S → mass v S ≤ 1/2
    · obtain ⟨x,hx⟩ := yes
      exact center_answer sym hv tv all hx
    have h3 (i) : 0 ≤ 3 * v i := mul_nonneg (by norm_num) (hv i)
    have t3 : mass (fun i ↦ 3 * v i) univ = 3 := by rw [scale_mass, tv, mul_one]
    have no : ¬∃ x, Center g (fun i ↦ 3 * v i) x := by
      rintro ⟨x,hx⟩
      apply yes
      refine ⟨x,?_⟩
      intro S js nx
      have h := hx S js nx
      rw [scale_mass] at h
      linarith only [h]
    have z := (without_center sym h3 t3 all no).scale (c := 1/3) (by norm_num)
    rw [show (fun i ↦ (1/3 : ℝ) * (3 * v i)) = v by funext; ring] at z
    exact z
  have revertScale : (fun i ↦ M * v i) = w := by
    funext i
    unfold v
    field_simp
  have z := cv.scale hm
  rw [revertScale] at z
  exact z

/-- A guarantee within 125/134 of every rival guarantee, with a matching
upper certificate against all connected regions. -/
theorem one_trap (sym : ∀ ⦃i j⦄, g i j → g j i)
    (hw : ∀ i, 0 ≤ w i) (all : Walks g univ) :
    ∃ m : ℝ, 0 ≤ m ∧ SmallPlay g w m ∧ Defense g w (134/125*m) ∧
      ∀ b, Rival g w b → 125/134*b ≤ m := by
  have j := walks_iff_joined.mp all
  obtain ⟨m,h,a,d⟩ := graph_certificate sym hw j
  refine ⟨m,h,?_,d,fun b rival ↦ ?_⟩
  · rcases h.eq_or_lt with z | pos
    · rw [← z]
      exact zero_play j
    · exact a.nonempty_support pos
  · linarith only [d.bounds rival]

/-- No bound is placed on the competing support. Since the graph is finite,
every distribution on its connected subsets can list its support. -/
def gameValue (g : V → V → Prop) (w : V → ℝ) : ℝ :=
  sSup {b : ℝ | Rival g w b}

theorem four_regions (sym : ∀ ⦃i j⦄, g i j → g j i)
    (hw : ∀ i, 0 ≤ w i) (all : Walks g univ) :
    ∃ m : ℝ, SmallPlay g w m ∧ 125/134*gameValue g w ≤ m ∧ m ≤ gameValue g w := by
  obtain ⟨m,_,a,d,_⟩ := one_trap sym hw all
  have l : {b : ℝ | Rival g w b}.Nonempty := ⟨m,a.rival⟩
  have ub : ∀ b ∈ {b : ℝ | Rival g w b}, b ≤ 134/125*m := fun _ h ↦ d.bounds h
  have bound : gameValue g w ≤ 134/125*m := csSup_le l ub
  exact ⟨m,a,by linarith only [bound],le_csSup ⟨_,ub⟩ (show m ∈ {b : ℝ | Rival g w b} from a.rival)⟩

/-- Strict improvement against the sharp single-partition benchmark. -/
theorem better_than_partition {r : ℝ} (h : r^2 = 2) :
    8 / (10-r) < (125/134 : ℝ) := by
  have bound : r < 178/125 := by
    linarith only [h,sq_nonneg (r-178/125)]
  apply (div_lt_iff₀ (by linarith only [bound] : 0 < 10-r)).2
  linarith only [bound]

end RootGame
end
