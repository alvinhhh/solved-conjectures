import FreshBall

noncomputable section
namespace ThreeCenters.Fresh
open Finset
open scoped Classical

variable {m e j d : ℕ} {s : Position m} {W : Crowd} {a b : Bool}

theorem off_side {v : Person} {R : ℕ} (h : cost m v (z b j) ≤ R)
    (hr : R < apart m) : ∃ x, v.1 = .side b x := by
  rw [cost_eq] at h
  cases hv : v.1 with
  | pin i => simp [hv,baseDist,z,block] at h; omega
  | side c x =>
    by_cases he : c = b
    · exact ⟨x,by rw [he]⟩
    · simp [hv,baseDist,z,block,he] at h; omega

theorem rival_bound (b : Bool) (W : Crowd) (hj : j ≤ m) :
    (captureBall (cost m) W (z b (j-1)) (cutoff m j + 1)).card ≤
      tally W (slice b (rival m j)) := by
  apply card_le_card
  intro v hv
  obtain ⟨vW,hv⟩ := mem_filter.mp hv
  obtain ⟨x,hx⟩ := off_side hv (cutoff_small hj)
  rw [cost_eq,hx,on_side] at hv
  refine mem_filter.mpr ⟨vW,?_⟩
  rw [hx]
  exact ⟨rfl, (Nat.le_add_right _ _).trans hv⟩

theorem pool_lower (b : Bool) (W : Crowd) (j m : ℕ) :
    tally W (slice b (hit m j)) ≤
    (captureBall (cost m) W (z b j) (cutoff m j + 1)).card := by
  apply tally_at
  rintro ⟨x,n⟩ _ hx
  cases x with
  | pin => exact False.elim hx
  | side c u =>
    obtain ⟨rfl,k⟩ := (show c = b ∧ hit m j u from hx)
    rw [cost_eq,on_side]
    exact Nat.add_le_add k (by unfold leaf; split <;> omega)

theorem Prepared.strict (p : Prepared e s a W) (h : regular m e W)
    (r : s.ready a) (lt : s.progress a < m) (b : Bool) :
    quotaAt m s.turn+5 ≤
      (W.filter fun v => ∀ y ∈ pool e s a, y ≠ z b (plan s a b) →
        cost m v (z b (plan s a b)) < cost m v y).card := by
  obtain ⟨ds,js,hd,hj,eq⟩ := p.sides b
  obtain ⟨h1,h2,h3⟩ := plan_bounds r lt b
  have reach : s.progress b ≤ plan s a b := by unfold plan; split <;> omega
  let j := plan s a b
  let d := anchor s b
  let P := fun x => d = j ∨ better m d j x
  have size : quotaAt m s.turn+5 ≤ tally W (slice b P) := by
    rw [eq]
    by_cases he : d = j
    · have all : P = (fun _ => True) := by funext x; simp [P,he]
      rw [all]
      exact le_trans (by unfold quotaAt; omega : quotaAt m s.turn + 5 ≤
        3 * multiplicity m + 1 + 5 * (s.turn+1)) (population _ (hd.cons le_rfl)
          ((hj.mono reach).cons le_rfl))
    · have next : j = d+1 := by omega
      have hjd : ledger (multiplicity m) (s.turn+1) (anchor s b::ds) (plan s a b::js) P =
          ledger (multiplicity m) (s.turn+1) (d::ds) ((d+1)::js) (better m d (d+1)) := by
        have f : P = better m d (d+1) := by funext u; simp [P,next]
        rw [f,show plan s a b = d+1 from next]
      rw [hjd]
      have hm : d < m := by omega
      have oldLast :
          ledger (multiplicity m) (s.turn+1) (d::ds) ((d+1)::js) (better m d (d+1)) ≥
            3*multiplicity m + 5*(s.turn+1) + 1 := by
        rw [ledger,mark_zero (first_seed _ (by omega : d < d+1)),next_fixed,
          total_cons,next_batch m le_rfl,hd.total_eq (fun _ hu => next_batch m hu),
          weight,mark_one (next_last m d),mark_one (next_far hm)]
        omega
      unfold quotaAt
      omega
  apply size.trans
  apply tally_at
  rintro ⟨x,n⟩ hv hx y hy hn
  cases x with
  | pin => exact False.elim hx
  | side c u =>
    obtain ⟨hc,hvP⟩ := (show c = b ∧ P u from hx)
    subst c
    rw [cost_eq,cost_eq,Nat.add_lt_add_iff_right]
    change baseDist m (.side b u) (z b j) < baseDist m (.side b u) y
    rw [on_side]
    by_cases hyb : ∃ v, y = .side b v
    · obtain ⟨v,rfl⟩ := hyb
      rcases pool_local r hy with rfl|rfl
      · exact (hn rfl).elim
      · have ne : d ≠ j := by intro he; exact hn (congrArg (z b) he)
        rw [on_side]
        exact hvP.resolve_left ne
    push Not at hyb
    rw [outside m u hyb]
    exact local_lt (h _ hv).1 h3

theorem Prepared.guard (p : Prepared e s a W) (h : regular m e W)
    (r : s.ready a) (lt : s.progress a < m) (b : Bool) :
    protectedAt m (quotaAt m s.turn+5) W (pool e s a) (z b (plan s a b)) := by
  obtain ⟨ds,js,hd,hj,eq⟩ := p.sides b
  obtain ⟨h1,h2,h3⟩ := plan_bounds r lt b
  have reach : s.progress b ≤ plan s a b := by unfold plan; split <;> omega
  let j := plan s a b
  refine ⟨p.strict h r lt b,cutoff m j + 1,?_,?_⟩
  · apply le_trans _ (pool_lower b W j m)
    rw [eq]
    apply le_trans _ (hit_count m _ ((hd.mono h1).cons h1) ((hj.mono reach).cons le_rfl))
    unfold quotaAt
    omega
  intro y hy hn
  by_cases same : ∃ u, y = .side b u
  · left
    obtain ⟨v,rfl⟩ := same
    rcases pool_local r hy with rfl|rfl
    · exact (hn rfl).elim
    · have ne : anchor s b ≠ plan s a b := by intro he; exact hn (congrArg (z b) he)
      have he : anchor s b = j - 1 := by unfold j; omega
      change (captureBall (cost m) W (z b (anchor s b)) _).card < _
      rw [he]
      apply lt_of_le_of_lt (rival_bound b W h3)
      rw [eq]
      apply lt_of_lt_of_le (rival_count _ _ (by omega) h3 hd.1 hj.1)
      unfold quotaAt
      omega
  right
  push Not at same
  apply disjoint_left.mpr
  intro v hy' hx
  have hv := (mem_filter.mp hy').2
  obtain ⟨x,hx'⟩ := off_side (mem_filter.mp hx).2 (cutoff_small h3)
  rw [cost_eq,hx',outside m x same] at hv
  exact (cutoff_small h3).not_ge ((Nat.le_add_right _ _).trans hv)

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.off_side
#print axioms ThreeCenters.Fresh.rival_bound
#print axioms ThreeCenters.Fresh.pool_lower
#print axioms ThreeCenters.Fresh.Prepared.strict
#print axioms ThreeCenters.Fresh.Prepared.guard
