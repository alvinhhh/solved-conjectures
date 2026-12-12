import FreshStep
import Mathlib.Tactic.Ring

noncomputable section
namespace ThreeCenters.Fresh
open Finset

def capacity (m e : ℕ) := (e+3) * quotaAt m (2*m)

def gap (m : ℕ) (A : ℝ) :=
  A * ((unitD m * 100 + 1 : ℕ) : ℝ) < ((unitD m * rad m : ℕ) : ℝ)

theorem big_gap {A : ℝ} (hA : 1 ≤ A) : ∃ m, 0 < m ∧ gap m A := by
  obtain ⟨m,h⟩ := exists_nat_gt (101*A)
  have hm : 0 < (m:ℝ) := by linarith
  have h1 : 1 ≤ (unitD m : ℝ) := by exact_mod_cast (unit_pos m)
  refine ⟨m,by exact_mod_cast hm,?_⟩
  unfold gap rad
  push_cast
  calc
    _ ≤ A * ((unitD m:ℝ)*101) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = unitD m * (101*A) := by ring
    _ < unitD m * ((60:ℝ)+m) := mul_lt_mul_of_pos_left (by linarith) (by linarith)

def fixedVoter : Node → Prop
  | .fan (.fixed _) => True
  | _ => False

variable {m e : ℕ} {s : Position m} {A : ℝ} {V : Crowd} {b : Bool}

theorem core_mass (d : Counts e s V) (b : Bool) :
    4 * multiplicity m ≤ tally V (slice b fixedVoter) := by
  obtain ⟨ds,js,_,_,eq⟩ := d.sides b
  have f : four (fixedTest fixedVoter) = 4 := four_all (fun _ _ => trivial)
  rw [eq,ledger,f]; omega

theorem at_end (hs : s.ready b) (hb : s.progress b = m) (g : gap m A)
    (h : regular m e V) {v : Person} (hv : v ∈ V) (hf : slice b fixedVoter v.1) :
    ∀ y ∈ team e s, A * (cost m v (origin b) : ℝ) < (cost m v y : ℝ) := by
  obtain ⟨u,p,hp⟩ : ∃ (u : Bool) (p : ℕ), v.1 = fan u (.fixed p) := by
    cases he : v.1 with
    | pin => rw [he] at hf; exact False.elim hf
    | side u x =>
      rw [he] at hf
      have hnx := (show u = b ∧ fixedVoter x from hf).2
      cases x with
      | fan a =>
        cases a with
        | fixed p => exact ⟨u,p,rfl⟩
        | _ => exact False.elim hnx
      | _ => exact False.elim hnx
  have he : u = b := by rw [hp] at hf; exact hf.1
  subst u
  have hl : leaf v = 1 := by simp [leaf,(h v hv).2.2.1 b _ hp]
  intro y hy
  have hcost : cost m v (origin b) = unitD m * 100 + 1 := by
    rw [cost_eq,hp,hl,at_goal,home]
  rw [hcost]
  apply g.trans_le
  apply Nat.cast_le.mpr
  rw [cost_eq,hp]
  apply le_trans _ (Nat.le_add_right _ _)
  by_cases hsame : ∃ x, y = .side b x
  · obtain ⟨x,rfl⟩ := hsame
    have hc := team_local hy
    rw [anchor_ready hs,hb] at hc
    have hx := or_self_iff.mp hc
    subst x
    change _ ≤ baseDist m (fan b (.fixed p)) (z b m)
    rw [on_fan,fare,mul_le_iff]
    unfold core phase
    omega
  push Not at hsame
  rw [outside m _ hsame,apart,mul_le_iff]
  unfold rad baseR
  omega

theorem fatal (g : gap m A) (d : Counts e s V) (h : regular m e V)
    (ht : s.terminal) : blocked m e A (team e s) V := by
  obtain ⟨b,hr,hb,_,hq,_⟩ := terminal_margins s ht
  refine ⟨origin b,trivial,?_⟩
  rw [quota_exact d.size]
  apply (hq.trans (core_mass d b)).trans
  exact tally_at fun _ hv hf => at_end hr hb g h hv hf

theorem cannot_survive (g : gap m A) (hs : sound s) (d : Counts e s V)
    (h : safe m e (capacity m e) A V (team e s)) : False := by
  have tr := s.force
  induction tr generalizing V with
  | stop ht => exact h.2 (.bad (fatal g d h.1 ht))
  | @advance s b hr lt _ ih =>
    have turn : s.turn < 2*m := by
      have f := s.bound false
      have t := s.bound true
      cases b <;> unfold Position.turn <;> omega
    have room : (e+3)*(quotaAt m s.turn+5) ≤ capacity m e :=
      Nat.mul_le_mul_left _ (by unfold quotaAt; omega)
    obtain ⟨s',W,mv,hs',d',h'⟩ := force_next hr lt hs d h room
    exact ih s' mv hs' d' h'

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.capacity
#print axioms ThreeCenters.Fresh.gap
#print axioms ThreeCenters.Fresh.big_gap
#print axioms ThreeCenters.Fresh.fixedVoter
#print axioms ThreeCenters.Fresh.core_mass
#print axioms ThreeCenters.Fresh.at_end
#print axioms ThreeCenters.Fresh.fatal
#print axioms ThreeCenters.Fresh.cannot_survive
