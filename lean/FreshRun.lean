import FreshOrder

noncomputable section
namespace ThreeCenters.Fresh
open Finset

variable {m e N n : ℕ} {s : Position m} {a : Bool} {A : ℝ}
  {V W : Crowd} {l xs : List Move}

def summary (e : ℕ) (V W : Crowd) (n : ℕ) (L : List Site) :=
  ∀ P, tally W P = tally V P + n * weight P (refill e) + weight P L

theorem summary.starting (e : ℕ) (V : Crowd) : summary e V V 0 [] := by
  intro P
  simp [weight]

theorem summary.append {L X : List Site} (p : summary e V W n L)
    (r : regular m e W) (gx : good m e X) :
    summary e V (grow W (refill e ++ X)) (n+1) (L ++ X) := by
  intro P
  rw [r.total (good_append.mpr ⟨refill_good,gx⟩),p,weight_append,weight_append,Nat.succ_mul]
  omega

theorem summary.next {L : List Site} {x : Site} (p : summary e V W n L)
    (r : regular m e W) : summary e V (push W x) n (L ++ [x]) := by
  intro P
  rw [r.add,p,weight_append,weight,weight]
  omega

theorem pad_empty {y : Site} (s : Position m) (e : ℕ) :
    weight (prefers m (team e s) y) (refill e) = 0 := by
  apply weight_zero
  intro z h
  obtain ⟨i,lo,hi,rfl⟩ := refill_mem.mp h
  exact selected (team_filled s e i lo hi)

/-- At the boundary between two triples. -/
structure Pause (s : Position m) (e N : ℕ) (A : ℝ) (a : Bool) (V W : Crowd)
    (n : ℕ) (l : List Move) : Prop where
  live : safe m e N A W (team e s)
  size : W.card = (e+3) * (quotaAt m s.turn + n)
  record : summary e V W n (tape s a l)

theorem Pause.extend (d : Counts e s V) (r : regular m e V) (p : Pause s e N A a V W n l)
    (room : (e+3) * (quotaAt m s.turn + (n+1)) ≤ N)
    (count : limit (n+1) (l ++ xs)) (len : xs.length ≤ 3) :
    let U := grow W (refill e ++ tape s a xs)
    safe m e N A U (team e s) ∧ U.card = W.card + e + xs.length ∧
      summary e V U (n+1) (tape s a (l ++ xs)) := by
  have g := tape_good s e a xs
  refine ⟨p.live.triple (team_filled s e) p.size room g (by simpa [tape] using len) ?_,?_,?_⟩
  · intro y hy x hx hp
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,t,_⟩ := claim hy hp
    have bound := (fees_bound s e a (l ++ xs) hy t).trans (count.get u)
    rw [tape,List.map_append,weight_append] at bound
    have h := initial_budget d r t
    unfold support at h ⊢
    rw [p.record, pad_empty]
    unfold tape
    omega
  · rw [p.live.1.size (good_append.mpr ⟨refill_good,g⟩),List.length_append,refill_size,
        tape,List.length_map,Nat.add_assoc]
  · unfold tape
    rw [List.map_append]
    exact p.record.append p.live.1 g

theorem Pause.complete (d : Counts e s V) (r : regular m e V) (p : Pause s e N A a V W n l)
    (room : (e+3) * (quotaAt m s.turn + (n+1)) ≤ N)
    (count : limit (n+1) (l ++ xs)) (len : xs.length = 3) :
    ∃ U, Pause s e N A a V U (n+1) (l ++ xs) := by
  obtain ⟨live,size,rec'⟩ := p.extend d r room count len.le
  refine ⟨_,live,?_,rec'⟩
  rw [size,p.size,len,← Nat.add_assoc, Nat.mul_succ]
  omega

theorem before_change (d : Counts e s V) (h : safe m e N A V (team e s)) (a : Bool)
    (room : (e+3) * (quotaAt m s.turn + 5) ≤ N) :
    ∃ W, safe m e N A W (team e s) ∧ W.card+1 = (e+3) * (quotaAt m s.turn + 5) ∧
      summary e V W 5 (tape s a prefix5) := by
  have hs (n : ℕ) (hn : n ≤ 5) : (e+3) * (quotaAt m s.turn + n) ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _)).trans room
  have p₀ : Pause s e N A a V V 0 [] := ⟨h,d.size,summary.starting e V⟩
  obtain ⟨V₁,p₁⟩ := p₀.complete (xs:=row1) d h.1 (hs 1 (by decide)) (by unfold limit; decide) rfl
  obtain ⟨V₂,p₂⟩ := p₁.complete (xs:=row2) d h.1 (hs 2 (by decide)) (by unfold limit; decide) rfl
  obtain ⟨V₃,p₃⟩ := p₂.complete (xs:=row3) d h.1 (hs 3 (by decide)) (by unfold limit; decide) rfl
  obtain ⟨V₄,p₄⟩ := p₃.complete (xs:=row4) d h.1 (hs 4 (by decide)) (by unfold limit; decide) rfl
  obtain ⟨live,size,rec'⟩ := p₄.extend (xs:=row5) d h.1 room (by unfold limit; decide) (by decide)
  refine ⟨_, live, ?_, rec'⟩
  rw [size,p₄.size,show row5.length = 2 from rfl]
  change (e+3)*(quotaAt m s.turn+4) + e + 2 + 1 = _
  rw [show quotaAt m s.turn + 5 = (quotaAt m s.turn + 4) + 1 from rfl, Nat.mul_succ _ (quotaAt m s.turn + 4)]
  omega

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.summary
#print axioms ThreeCenters.Fresh.summary.starting
#print axioms ThreeCenters.Fresh.summary.append
#print axioms ThreeCenters.Fresh.summary.next
#print axioms ThreeCenters.Fresh.pad_empty
#print axioms ThreeCenters.Fresh.Pause
#print axioms ThreeCenters.Fresh.Pause.extend
#print axioms ThreeCenters.Fresh.Pause.complete
#print axioms ThreeCenters.Fresh.before_change
