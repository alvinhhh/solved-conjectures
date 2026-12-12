import FreshRun

noncomputable section
namespace ThreeCenters.Fresh
open Finset

variable {m e : ℕ} {s s' : Position m} {a b : Bool}
  {V W : Crowd}

def finalVote (s : Position m) (a : Bool) := fan a (.last (s.progress a + 1))
def whole (s : Position m) (a : Bool) := tape s a prefix5 ++ [finalVote s a]

theorem rotated (f : ℕ → Prop) (i : ℕ) :
    mark (f (slot i 0)) + mark (f (slot i 1)) +
    mark (f (slot i 2)) + mark (f (slot i 3)) = four f := by
  have h (j : ℕ) : slot i j = (i%4+j)%4 := by unfold slot; omega
  simp only [h,four]
  have hv : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  rcases hv with h0|h0|h0|h0 <;> rw [h0] <;> norm_num <;> omega

theorem whole_pin (s : Position m) (a : Bool) (i : ℕ) :
    weight (atPin i) (whole s a) = mark (i = 0) := by
  simp [atPin,whole,finalVote,tape,prefix5,prefix4,prefix3,prefix2,prefix1,
    row1,row2,row3,row4,row5,Move.place,weight,fan,eq_comm]

theorem whole_side (s : Position m) (a b : Bool) (P : Node → Prop) :
    weight (slice b P) (whole s a) =
      four (helperTest P (anchor s b)) + mark (lastTest P (plan s a b)) +
      2 * mark (P (.fan .far)) := by
  rw [← rotated _ (s.progress b)]
  cases a <;> cases b <;>
    simp [slice,whole,finalVote,tape,prefix5,prefix4,prefix3,prefix2,prefix1,
      row1,row2,row3,row4,row5,Move.place,weight,fan,plan,helperTest,lastTest] <;> omega

structure Prepared (e : ℕ) (s : Position m) (a : Bool) (W : Crowd) : Prop where
  size : W.card = (e+3) * (quotaAt m s.turn + 5)
  pins : ∀ i, 1 ≤ i → i ≤ e → tally W (atPin i) = quotaAt m s.turn + 5
  center : tally W (atPin 0) = multiplicity m + 1 + (s.turn+1)
  sides : ∀ b, ∃ ds js, below ds s.turn (anchor s b) ∧ below js s.turn (s.progress b) ∧
    agrees W b (multiplicity m) (s.turn+1) (anchor s b::ds) (plan s a b::js)

theorem prepare (d : Counts e s V) (p : summary e V W 5 (whole s a))
    (size : W.card = (e+3) * (quotaAt m s.turn + 5)) : Prepared e s a W := by
  refine ⟨size,?_,?_,?_⟩
  · intro i hi he
    rw [p,d.pins i hi he,refill_at,whole_pin,ite_eq_left ⟨hi,he⟩,mark_zero (by omega : i ≠ 0)]
  · rw [p,d.center,refill_at,whole_pin]; simp; omega
  · intro b
    obtain ⟨ds,js,hd,hj,eq⟩ := d.sides b
    refine ⟨ds,js,hd,hj,?_⟩
    intro P
    rw [p,eq,refill_slice,whole_side,ledger,ledger,total_cons,weight]
    rw [Nat.mul_succ,Nat.add_mul]
    omega

theorem Prepared.after_step (p : Prepared e s a W) (hs : sound s) (h : s.step s' a) :
    Counts e s' W := by
  obtain ⟨_,ht,hp,hd⟩ := step_data hs h
  have q : quotaAt m s'.turn = quotaAt m s.turn + 5 := by unfold quotaAt; omega
  refine ⟨by rw [q,p.size],?_,by rw [ht,p.center],?_⟩
  · intro i lo hi
    rw [q,p.pins i lo hi]
  intro b
  obtain ⟨ds,js,u,v,eq⟩ := p.sides b
  have ge : s.progress b ≤ plan s a b := by unfold plan; split <;> omega
  rw [ht,hp]
  exact ⟨_,_,(u.mono (hd b)).cons (hd b),(v.mono ge).cons le_rfl,eq⟩

theorem Prepared.proposal (p : Prepared e s a W) (reg : regular m e W)
    (r : s.ready a) (lt : s.progress a < m) :
    support m (team e s) (z a (s.progress a + 1)) W = quotaAt m s.turn + 5 := by
  obtain ⟨ds,js,hd,hj,eq⟩ := p.sides a
  rw [exact_side reg r lt,eq,plan,ite_eq_left rfl,
    swap_count _ (hd.mono (anchor_le s a)) hj lt (anchor_le s a)]
  unfold quotaAt
  omega

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.finalVote
#print axioms ThreeCenters.Fresh.whole
#print axioms ThreeCenters.Fresh.rotated
#print axioms ThreeCenters.Fresh.whole_pin
#print axioms ThreeCenters.Fresh.whole_side
#print axioms ThreeCenters.Fresh.Prepared
#print axioms ThreeCenters.Fresh.prepare
#print axioms ThreeCenters.Fresh.Prepared.after_step
#print axioms ThreeCenters.Fresh.Prepared.proposal
