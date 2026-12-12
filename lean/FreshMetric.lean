import FreshSpace
import Mathlib.Data.Set.Finite.Range

namespace ThreeCenters.Fresh

variable {m e : ℕ}

theorem apart_pos (m : ℕ) : 0 < apart m :=
  Nat.mul_pos (unit_pos m) (Nat.mul_pos (by decide) (by unfold baseR; omega))

theorem edge_le {x y : Node} (hx : x.valid m) (hy : y.valid m) :
    edge m x y < apart m := by
  apply lt_of_le_of_lt (edge_bounds hx hy).2
  rw [apart,mul_lt_iff]
  have h := height_bounds hx
  have k := height_bounds hy
  omega

theorem block_symm (m : ℕ) (a b : Site) : block m a b = block m b a := by
  cases a <;> cases b <;> simp [block, edge_symm, eq_comm]

private theorem block_pos {x y : Site} (hx : valid m e x) (hy : valid m e y) :
    0 < block m x y := by
  cases x <;> cases y <;> simp only [block,valid] at * <;> try exact apart_pos m
  split
  · refine lt_of_lt_of_le (Nat.mul_pos (unit_pos m) ?_) (edge_bounds hx hy).1
    exact lt_of_lt_of_le (height_bounds hx).1 (le_max_left _ _)
  · exact apart_pos m

private theorem block_le {x y : Site} (hx : valid m e x) (hy : valid m e y) :
    block m x y ≤ apart m := by
  cases x <;> cases y <;> simp only [block,valid] at * <;> try exact le_rfl
  split
  · exact (edge_le hx hy).le
  · exact le_rfl

private theorem block_tri {x y z : Site} (hx : valid m e x) (hy : valid m e y)
    (hz : valid m e z) : block m x z ≤ block m x y + block m y z := by
  by_cases h : block m x y = apart m
  · rw [h]; exact (block_le hx hz).trans (Nat.le_add_right _ _)
  by_cases k : block m y z = apart m
  · rw [k]; exact (block_le hx hz).trans (Nat.le_add_left _ _)
  cases x with
  | pin => exact (h rfl).elim
  | side a i =>
    cases y with
    | pin => exact (h rfl).elim
    | side b j =>
      cases z with
      | pin => exact (k rfl).elim
      | side c l =>
        have hab : a = b := by by_contra hn; exact h (by simp [block,hn])
        have hbc : b = c := by by_contra hn; exact k (by simp [block,hn])
        subst c b
        simp only [block, ite_true, valid] at *
        apply (edge_bounds hx hz).2.trans
        rw [Nat.mul_add]
        exact Nat.add_le_add
          ((Nat.mul_le_mul_left _ (le_max_left _ _)).trans (edge_bounds hx hy).1)
          ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans (edge_bounds hy hz).1)

theorem dist_symm (m : ℕ) (p q : Person) : dist m p q = dist m q p := by
  simp only [dist,baseDist,block_symm,eq_comm]
  split_ifs <;> omega

theorem dist_zero {N : ℕ} {p q : Person} (hp : legal m e N p) (hq : legal m e N q) :
    dist m p q = 0 ↔ p = q := by
  by_cases he : p = q
  · simp [dist, he]
  have pos := block_pos hp.1 hq.1
  have sep : p.1 = q.1 → p.2 = 0 → q.2 = 0 → False :=
    fun a b c => he (Prod.ext a (b.trans c.symm))
  rw [iff_false_intro he, iff_false]
  simp only [dist, he, ite_false, baseDist,leaf]
  intro h
  split_ifs at h <;> first | omega | exact sep (by assumption) (by assumption) (by assumption)

theorem dist_tri {N : ℕ} {p q r : Person} (hp : legal m e N p)
    (hq : legal m e N q) (hr : legal m e N r) :
    dist m p r ≤ dist m p q + dist m q r := by
  by_cases hpq : p = q
  · subst q; simp [dist]
  by_cases hqr : q = r
  · subst r; simp [dist]
  have base : baseDist m p.1 r.1 ≤ baseDist m p.1 q.1 + baseDist m q.1 r.1 := by
    by_cases a : p.1 = q.1
    · rw [a]; omega
    by_cases b : q.1 = r.1
    · rw [b]; omega
    have := block_tri hp.1 hq.1 hr.1
    unfold baseDist
    rw [ite_eq_right a,ite_eq_right b]
    split <;> omega
  simp only [dist,hpq,hqr,ite_false]
  split <;> omega

private def nodes (m : ℕ) : List Node :=
  .goal :: .fan .far :: (List.range (m+1)).map Node.z ++
  (List.range 4).map (fun p => .fan (.fixed p)) ++
  (List.range (m+1)).map (fun i => .fan (.last i)) ++
  (List.range 4).flatMap fun p => (List.range (m+1)).map fun i => .fan (.batch p i)

private theorem mem_nodes {x : Node} (hx : x.valid m) : x ∈ nodes m := by
  cases x with
  | fan g => cases g <;> simp [nodes,Node.valid,Group.valid] at * <;> omega
  | z _ => simp [nodes,Node.valid] at *; omega
  | goal => simp [nodes]

theorem valid_finite (m e : ℕ) : Set.Finite {y | valid m e y} := by
  let L := (nodes m).map (Site.side false) ++ (nodes m).map (Site.side true) ++
    (List.range (e+1)).map Site.pin
  apply (L.toFinset.finite_toSet).subset
  intro y hy
  change valid m e y at hy
  cases y with
  | pin i => simp [L]; exact Nat.lt_succ_of_le hy
  | side b x =>
    have := mem_nodes (m:=m) (x:=x) hy
    cases b <;> simp [L,this]

theorem legal_finite (m e N : ℕ) : Set.Finite {p | legal m e N p} := by
  let := (valid_finite m e).fintype
  let f : {x : Site | valid m e x} × Fin (N+1) → Person := fun p => (p.1.val,p.2.val)
  refine (Set.finite_range f).subset ?_
  rintro ⟨x, i⟩ ⟨hx, hi⟩
  exact ⟨(⟨x,hx⟩,⟨i,Nat.lt_succ_of_le hi⟩),rfl⟩

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.apart_pos
#print axioms ThreeCenters.Fresh.edge_le
#print axioms ThreeCenters.Fresh.block_symm
#print axioms ThreeCenters.Fresh.dist_symm
#print axioms ThreeCenters.Fresh.dist_zero
#print axioms ThreeCenters.Fresh.dist_tri
#print axioms ThreeCenters.Fresh.valid_finite
#print axioms ThreeCenters.Fresh.legal_finite
