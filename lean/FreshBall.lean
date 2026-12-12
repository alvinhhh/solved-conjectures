import FreshUpdate

noncomputable section
namespace ThreeCenters.Fresh
open Finset

def cutoff (m j : ℕ) := unitD m * (rad j + 6)
def hit (m j : ℕ) (x : Node) := localD m x j ≤ cutoff m j
def rival (m j : ℕ) (x : Node) := localD m x (j-1) ≤ cutoff m j + 1

variable {m e j t c i d : ℕ} {ds js : List ℕ}

theorem cutoff_small (hj : j ≤ m) : cutoff m j + 1 < apart m := by
  have h := Nat.mul_le_mul_left (unitD m) (show rad j + 6 + 2 ≤ 4 * baseR m by
    unfold rad baseR; omega)
  rw [Nat.mul_add] at h
  unfold cutoff apart
  have hp := unit_pos m
  omega

theorem farther {x : ℕ} (hp : 0 < m) (hx : rad j + 6 < x) :
    cutoff m j + 1 < unitD m * x := by
  have h := Nat.mul_le_mul_left (unitD m) (show rad j + 6 + 1 ≤ x from hx)
  rw [Nat.mul_succ] at h
  unfold cutoff unitD at *
  omega

theorem seed_hit (m j : ℕ) : hit m j (.z 0) := by
  rw [hit,at_seed,cutoff]
  split
  · omega
  · rw [mul_le_iff]; omega

theorem core_hit (m j : ℕ) : four (fixedTest (hit m j)) = 3 := by
  apply four_three (u:=3) (by decide)
  intro p hp
  simp only [fixedTest, hit, localD,reduceCtorEq,ite_false,edge,fare,cutoff,mul_le_iff,
    core_capture_iff hp]
  omega

theorem help_hit (m : ℕ) (hd : d ≤ j) :
    four (helperTest (hit m j) d) = 4 := by
  apply four_all
  intro p _
  simp only [helperTest,hit,localD,reduceCtorEq,ite_false,edge,fare,cutoff,mul_le_iff]
  exact helper_capture p hd

theorem last_hit (m : ℕ) (hi : i ≤ j) : lastTest (hit m j) i := by
  simp only [lastTest,hit,localD,reduceCtorEq,ite_false,edge,fare,cutoff,mul_le_iff]
  exact special_capture hi

theorem hit_count (m c : ℕ) (hd : below ds t j) (hj : below js t j) :
    3*c+1+5*t ≤ ledger c t ds js (hit m j) := by
  rw [ledger,mark_one (seed_hit m j),core_hit,hd.total_eq (fun _ h => help_hit m h),
    hj.weight_full (fun _ h => last_hit m h)]
  omega

theorem rival_count (c d : ℕ) (hj : 0 < j) (hm : j ≤ m)
    (hd : ds.length = t) (hs : js.length = t) :
    ledger c (t+1) (d::ds) (j::js) (rival m j) < 3*c+1+5*(t+1) := by
  have hp : 0 < m := hj.trans_le hm
  have hcore : four (fixedTest (rival m j)) ≤ 3 := by
    apply four_miss (u:=3) (by decide)
    simp only [fixedTest,rival,localD,reduceCtorEq,ite_false,edge,fare]
    exact (farther hp (predecessor_misses_core j)).not_ge
  have hlast : ¬lastTest (rival m j) j := by
    simp only [lastTest,rival,localD,reduceCtorEq,ite_false,edge,fare]
    exact (farther hp (predecessor_misses_special hj)).not_ge
  have hfar : ¬rival m j (.fan .far) := by
    simp only [rival,localD,reduceCtorEq,ite_false,edge,fare]
    have := farther (j:=j) (x:=baseR m) hp (by unfold baseR rad; omega)
    omega
  have helpers (l : List ℕ) :
      total (fun d => four (helperTest (rival m j) d)) l ≤ l.length * 4 := by
    induction l with
    | nil => exact le_rfl
    | cons d l ih =>
      rw [total_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (four_le _)
  have h := helpers (d::ds)
  rw [List.length_cons,hd] at h
  have h1 := Nat.mul_le_mul_left c hcore
  have h2 := weight_le (lastTest (rival m j)) js
  have h3 := mark_le (rival m j (.z 0))
  rw [ledger,weight,mark_zero hlast,mark_zero hfar,Nat.mul_zero]
  omega

theorem population (c : ℕ) (hd : below ds t j) (hj : below js t i) :
    3*c+1+5*t ≤ ledger c t ds js (fun _ => True) := by
  have h0 : four (fixedTest (fun _ => True)) = 4 := four_all fun _ _ => trivial
  have h1 (d : ℕ) : four (helperTest (fun _ => True) d) = 4 := four_all fun _ _ => trivial
  rw [ledger,h0,hd.total_eq (fun i _ => h1 i),hj.weight_full (P:=lastTest (fun _ => True)) (fun _ _ => trivial),mark_true]
  omega

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.cutoff
#print axioms ThreeCenters.Fresh.hit
#print axioms ThreeCenters.Fresh.rival
#print axioms ThreeCenters.Fresh.cutoff_small
#print axioms ThreeCenters.Fresh.farther
#print axioms ThreeCenters.Fresh.seed_hit
#print axioms ThreeCenters.Fresh.core_hit
#print axioms ThreeCenters.Fresh.help_hit
#print axioms ThreeCenters.Fresh.last_hit
#print axioms ThreeCenters.Fresh.hit_count
#print axioms ThreeCenters.Fresh.rival_count
#print axioms ThreeCenters.Fresh.population
