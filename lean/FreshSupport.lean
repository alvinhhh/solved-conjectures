import FreshLedger

noncomputable section
namespace ThreeCenters.Fresh
open Finset

variable {m e a d i j t c : ℕ} {s : Position m} {b : Bool}
  {V : Crowd} {ds js : List ℕ}

def better (m a i : ℕ) (x : Node) := localD m x i < localD m x a

theorem later_fixed (m : ℕ) (h : a < i) :
    four (fixedTest (better m a i)) ≤ 3 := by
  apply four_miss (Nat.mod_lt a (by decide : 0 < 4))
  simp only [fixedTest,better,localD,reduceCtorEq,ite_false,edge,fare,mul_lt_iff,core]
  have := first_phase_later h
  omega

theorem later_batch (m : ℕ) (hd : d ≤ a) (h : a < i) :
    four (helperTest (better m a i) d) ≤ 3 := by
  apply four_miss (Nat.mod_lt a (by decide : 0 < 4))
  simp only [helperTest,better,localD,reduceCtorEq,ite_false,edge,fare,mul_lt_iff]
  exact (first_helper_later hd h).not_gt

theorem next_fixed (m a : ℕ) :
    four (fixedTest (better m a (a+1))) = 3 := by
  apply four_three (Nat.mod_lt a (by decide : 0 < 4))
  intro p hp
  simp [fixedTest,better,localD,edge,fare,mul_lt_iff,core,phase_next_iff hp]

theorem next_batch (m : ℕ) (hd : d ≤ a) :
    four (helperTest (better m a (a+1)) d) = 3 := by
  apply four_three (Nat.mod_lt a (by decide : 0 < 4))
  intro p hp
  simp [helperTest,better,localD,edge,fare,mul_lt_iff,helper,max_eq_left hd,
    max_eq_left (show d ≤ a+1 by omega),phase_next_iff hp]

theorem prior_last (m : ℕ) (hj : j ≤ a) (hi : a < i) :
    ¬lastTest (better m a i) j := by
  simp only [lastTest,better,localD,reduceCtorEq,ite_false,edge,fare,mul_lt_iff]
  unfold special rad
  split_ifs <;> omega

theorem first_seed (m : ℕ) (hi : a < i) : ¬better m a i (.z 0) := by
  rw [better,at_seed,at_seed]
  split_ifs <;> first | omega | rw [mul_lt_iff]; unfold rad; omega

theorem next_far (ha : a < m) : better m a (a+1) (.fan .far) := by
  simp only [better,localD,reduceCtorEq,ite_false,edge,fare]
  omega

theorem next_last (m a : ℕ) : lastTest (better m a (a+1)) (a+1) := by
  simp only [lastTest,better,localD,reduceCtorEq,ite_false,edge,fare,mul_lt_iff]
  exact (special_prefers_iff (j:=a+1) (by omega)).2 rfl

theorem old_count_le (m c : ℕ) (hd : below ds t a) (hj : below js t a) (hi : a < i) :
    ledger c t ds js (better m a i) ≤ 3*c + 5*t := by
  rw [ledger,mark_zero (first_seed m hi), weight_zero (fun j h => prior_last m (hj.2 j h) hi)]
  have hf := Nat.mul_le_mul_left c (later_fixed m hi)
  have hb := hd.total_le (fun _ hu => later_batch m hu hi)
  have hr := Nat.mul_le_mul_left (2*t) (mark_le (better m a i (.fan .far)))
  omega

theorem old_count_eq (c : ℕ) (hd : below ds t a) (hj : below js t a) (ha : a < m) :
    ledger c t ds js (better m a (a+1)) = 3*c + 5*t := by
  have hi : a < a+1 := Nat.lt_succ_self _
  rw [ledger,mark_zero (first_seed m hi),next_fixed,
    hd.total_eq (fun _ hu => next_batch m hu),
    weight_zero (fun j h => prior_last m (hj.2 j h) hi),mark_one (next_far ha)]
  omega

theorem swap_count (c : ℕ) (hd : below ds t a) (hj : below js t a) (ha : a < m)
    (hd' : d ≤ a) :
    ledger c (t+1) (d::ds) ((a+1)::js) (better m a (a+1)) = 3*c + 5*(t+1) + 1 := by
  have hi : a < a+1 := Nat.lt_succ_self _
  rw [ledger,mark_zero (first_seed m hi),next_fixed,total_cons,next_batch m hd',
    hd.total_eq (fun _ hu => next_batch m hu), weight,mark_one (next_last m a),
    weight_zero (fun j h => prior_last m (hj.2 j h) hi),mark_one (next_far ha)]
  omega

theorem across {x : Node} {u : Bool} (hx : x.valid m) (hu : u ≠ b) :
    ¬ prefers m (team e s) (z b i) (.side u x) := by
  intro h
  obtain ⟨v,eq⟩ := stays_local hx h
  exact hu (by simpa [z,eq_comm] using (congrArg (fun l =>
    match l with | Site.side k _ => k | .pin _ => false) eq.symm))

theorem restrict_side (h : regular m e V) (s : Position m) (b : Bool) (i : ℕ) :
    support m (team e s) (z b i) V ≤ tally V (slice b (better m (s.progress b) i)) := by
  apply tally_mono
  rintro ⟨x,n⟩ hx hp
  cases x with
  | pin j => have he := pin_only hp; cases he
  | side u x =>
    have hv : x.valid m := (h _ hx).1
    by_cases hu : u = b
    · subst u
      have hh := hp _ (is_current s e b)
      exact ⟨rfl, by simpa only [on_side,better] using
        (show baseDist m (.side b x) (z b i) < baseDist m (.side b x) (z b (s.progress b)) from hh)⟩
    · exact (across hv hu hp).elim

theorem exact_side (h : regular m e V) (r : s.ready b) (hi : i ≤ m) :
    support m (team e s) (z b i) V = tally V (slice b (better m (s.progress b) i)) := by
  apply Nat.le_antisymm (restrict_side h s b i)
  apply tally_mono
  rintro ⟨x,n⟩ hx hp
  cases x with
  | pin => exact False.elim hp
  | side u x =>
    obtain ⟨rfl,hp⟩ := (show u = b ∧ better m (s.progress b) i x from hp)
    apply (prefer_iff (x:=x) (m:=m) (h _ hx).1 hi).2
    rw [anchor_ready r]
    exact ⟨hp,hp⟩

theorem Counts.bound (d : Counts e s V) (h : regular m e V) (hi : s.progress b < i) :
    support m (team e s) (z b i) V ≤ 3 * multiplicity m + 5 * s.turn := by
  obtain ⟨ds,js,hd,hj,eq⟩ := d.sides b
  apply (restrict_side h s b i).trans
  rw [eq]
  exact old_count_le _ _ (hd.mono (anchor_le s b)) hj hi

theorem pin_bound (V : Crowd) (s : Position m) (e : ℕ) :
    support m (team e s) (.pin 0) V ≤ tally V (atPin 0) := by
  apply tally_mono
  rintro ⟨x,n⟩ hx hp
  cases x with
  | pin j => exact (pin_only hp).symm
  | side b x =>
    have ho := hp _ (is_current s e (!b))
    simp [z,baseDist,block] at ho

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.better
#print axioms ThreeCenters.Fresh.later_fixed
#print axioms ThreeCenters.Fresh.later_batch
#print axioms ThreeCenters.Fresh.next_fixed
#print axioms ThreeCenters.Fresh.next_batch
#print axioms ThreeCenters.Fresh.prior_last
#print axioms ThreeCenters.Fresh.first_seed
#print axioms ThreeCenters.Fresh.next_far
#print axioms ThreeCenters.Fresh.next_last
#print axioms ThreeCenters.Fresh.old_count_le
#print axioms ThreeCenters.Fresh.old_count_eq
#print axioms ThreeCenters.Fresh.swap_count
#print axioms ThreeCenters.Fresh.across
#print axioms ThreeCenters.Fresh.restrict_side
#print axioms ThreeCenters.Fresh.exact_side
#print axioms ThreeCenters.Fresh.Counts.bound
#print axioms ThreeCenters.Fresh.pin_bound
