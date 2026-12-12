import FreshRetain

noncomputable section
namespace ThreeCenters.Fresh
open Finset

variable {m e N : ℕ} {A : ℝ} {s : Position m} {V W : Crowd} {a : Bool}

theorem pin_dist (m i : ℕ) (v : Person) (h : v.1 = .pin i) :
    cost m v (.pin i) ≤ 1 ∧ ∀ z, z ≠ .pin i → 1 < cost m v z := by
  simp only [cost_eq,h,baseDist,ite_true,Nat.zero_add]
  constructor
  · unfold leaf; split <;> omega
  intro z hz
  rw [ite_eq_right (Ne.symm hz)]
  simp only [block]
  have hp : 1 < apart m :=
    Nat.lt_of_lt_of_le (by show 1 < 4 * baseR m; unfold baseR; omega)
      (Nat.le_mul_of_pos_left _ (unit_pos m))
  omega

theorem Prepared.pad (p : Prepared e s a W) (T : Panel) (i : ℕ)
    (lo : 1 ≤ i) (hi : i ≤ e) :
    protectedAt m (quotaAt m s.turn+5) W T (.pin i) := by
  refine ⟨?_,1,?_,?_⟩
  · rw [← p.pins i lo hi]
    apply tally_at
    intro v _ hv z _ hn
    obtain ⟨h,k⟩ := pin_dist m i v hv
    exact h.trans_lt (k z hn)
  · rw [← p.pins i lo hi]
    apply tally_at
    exact fun v _ hv => (pin_dist _ _ v hv).1
  intro z _ hn
  right
  apply disjoint_left.mpr
  intro v hz hv
  have pc := (mem_filter.mp hv).2
  have eq : v.1 = .pin i := by
    by_contra h
    rw [cost_eq,baseDist,ite_eq_right h] at pc
    have g : block m v.1 (.pin i) = apart m := by cases v.1 <;> rfl
    have hp : 1 < apart m :=
      Nat.lt_of_lt_of_le (by show 1 < 4 * baseR m; unfold baseR; omega)
        (Nat.le_mul_of_pos_left _ (unit_pos m))
    omega
  exact ((pin_dist m i v eq).2 z hn).not_ge (mem_filter.mp hz).2

theorem Prepared.project_reply (p : Prepared e s a W) (h : regular m e W)
    (r : s.ready a) (lt : s.progress a < m) {D : Panel}
    (sz : D.card = e + 3) (sub : D ⊆ pool e s a)
    (resp : reply m (quotaAt m s.turn+5) (pool e s a) D W) :
    ∃ s', s.step s' a ∧ team e s' = D := by
  apply project r lt sz sub
  · intro x hx
    have mem : x ∈ pool e s a := mem_union_right _ hx
    obtain ⟨i,lo,hi,rfl⟩ := pads_mem.mp hx
    exact resp.retain (by omega) mem (p.pad _ i lo hi)
  · intro b
    exact resp.retain (by omega) (pool_main e s a b) (p.guard h r lt b)

theorem force_next (r : s.ready a) (lt : s.progress a < m)
    (hs : sound s) (d : Counts e s V) (sV : safe m e N A V (team e s))
    (room : (e+3) * (quotaAt m s.turn + 5) ≤ N) :
    ∃ s' W, s.step s' a ∧ sound s' ∧ Counts e s' W ∧ safe m e N A W (team e s') := by
  obtain ⟨U,hu,sz,rec'⟩ := before_change d sV a room
  let y := z a (s.progress a+1)
  let x := finalVote s a
  let v := newest U x
  let W := push U x
  have ok : entry m e x := lt
  have reg : regular m e W := hu.1.grow ok
  have ws : W.card = (e+3) * (quotaAt m s.turn + 5) := (hu.1.inc x).trans sz
  have p : Prepared e s a W := prepare d (rec'.next hu.1) ws
  have q := quota_exact ws
  have qu : quota e U.card = quotaAt m s.turn + 5 := by
    apply quota_between (q:=quotaAt m s.turn+4)
    · rw [show quotaAt m s.turn+5 = (quotaAt m s.turn+4)+1 from rfl,
          Nat.mul_succ _ (quotaAt m s.turn+4)] at sz
      omega
    · exact (Nat.le_succ _).trans sz.le
  have post : support m (team e s) y W = quotaAt m s.turn + 5 := p.proposal reg r lt
  have allowedY : allowed m e y := lt
  have only : ∀ z', fresh m e (team e s) W v z' ↔ z' = y := by
    intro z'
    constructor
    · rintro ⟨hy,hp,_⟩
      exact (new_last r lt hy).mp hp
    · rintro rfl
      exact ⟨allowedY,(new_last r lt allowedY).mpr rfl,q.le.trans post.ge⟩
  have pre : support m (team e s) y U + 1 = quota e U.card := by
    have k : prefers m (team e s) y x := (new_last r lt allowedY).mpr rfl
    unfold support at post ⊢
    rw [show W = push U x from rfl, hu.1.add,mark_one k] at post
    exact post.trans qu.symm
  by_contra no
  apply hu.2
  refine .force (v:=v) (y:=y) ⟨ok.validSite,sz.le.trans room⟩ (hu.1.new x)
    only (qu.trans q.symm) pre (post.trans qu.symm) ?_
  intro D hD sub resp
  rw [qu,← pool_eq] at resp
  rw [← pool_eq] at sub
  obtain ⟨s',step,he⟩ := p.project_reply reg r lt hD sub resp
  by_contra good
  exact no ⟨s',W,step,(step_data hs step).1,p.after_step hs step,reg,he.symm ▸ good⟩

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.pin_dist
#print axioms ThreeCenters.Fresh.Prepared.pad
#print axioms ThreeCenters.Fresh.Prepared.project_reply
#print axioms ThreeCenters.Fresh.force_next
