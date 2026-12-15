import ExpressPhase

namespace ExpressPath

/-- The regular blocks have J digits of length L. In each digit one
designated pair of adjacent positions implements the gate instructions. -/
def Layout (jump : ℕ → ℕ) (L J D blocks : ℕ) : Prop :=
  ∀ u < blocks, ∃ g, Gates jump g D J ∧ ∀ i < J,
    u*(J*L)+i*L ≤ g i ∧ g i < u*(J*L)+(i+1)*L

variable {jump c : ℕ → ℕ} {L J D blocks u v x y B : ℕ}

private theorem digit {a : ℕ} (hL : 0 < L) (ha : a ≤ x) (hx : x < a+J*L) :
    ∃ i < J, a+i*L ≤ x ∧ x < a+(i+1)*L := by
  have lt := (Nat.div_lt_iff_lt_mul hL).2 (show x-a < J*L by omega)
  have lo := Nat.div_mul_le_self (x-a) L
  have hi := (Nat.div_lt_iff_lt_mul hL).1 (Nat.lt_succ_self ((x-a)/L))
  change x-a < ((x-a)/L+1)*L at hi
  exact ⟨_,lt,by omega,by omega⟩

theorem block_route (layout : Layout jump L J D blocks) (hL : 0 < L) (hB : B = J*L)
    (hu : u < blocks) (hy : u*B ≤ y) (le : y ≤ x) (hx : x < (u+1)*B) :
    Route jump x y (4*L+4*D) := by
  subst B
  obtain ⟨g,G,hg⟩ := layout u hu
  rw [Nat.succ_mul] at hx
  obtain ⟨i,hi,xi,ix⟩ := digit hL (hy.trans le) hx
  obtain ⟨j,hj,yj,jy⟩ := digit hL hy (le.trans_lt hx)
  by_cases h : i ≤ j+1
  · have e := Nat.mul_le_mul_right L (Nat.succ_le_succ h)
    change (i+1)*L ≤ (j+1+1)*L at e
    rw [Nat.succ_mul (j+1),Nat.succ_mul j] at e
    exact (descent le).relax (by omega)
  have jk : j+1 ≤ i-1 := by omega
  obtain ⟨am,ap⟩ := hg (i-1) (by omega)
  obtain ⟨bm,bp⟩ := hg (j+1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at ap
  have e := Nat.succ_mul (i-1) L
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ i)] at e
  rw [Nat.succ_mul i] at ix
  rw [Nat.succ_mul (j+1),Nat.succ_mul j] at bp
  have lo := descent (jump:=jump) (show g (i-1) ≤ x by omega)
  have hi' := descent (jump:=jump) (show y ≤ g (j+1) by omega)
  exact ((lo.join (local_route G (by omega) jk)).join hi').relax (by omega)

private theorem outer (tree : Tree jump c B (blocks-1)) (hc : StrictMono c)
    (under : ∀ i < blocks-1, c i < 2^B) (pos : 0 < B) (hu : u < blocks) (lt : v < u) :
    Route jump (u*B) ((v+1)*B-1) (B+1) := by
  have hpos := Nat.mul_pos (show 0 < u by omega) pos
  have first : Route jump (u*B) (u*B-1) 1 := by
    simpa only [Nat.sub_add_cancel hpos] using (Route.pred (jump:=jump) (u*B-1))
  by_cases h : u = v+1
  · subst u
    exact first.relax (by omega)
  have y : u-2 < blocks-1 := by omega
  have mid := tree_route hc tree B le_rfl v (u-2) y (by omega)
    (by rw [Nat.div_eq_of_lt (under v (by omega)), Nat.div_eq_of_lt (under _ y)])
  have e : (u-2+1)*B + B = u*B := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,show u-2+1+1 = u by omega]
  have hpos' := Nat.mul_pos (show 0 < u-2+1 by omega) pos
  rw [show node B (u-2) B = u*B-1 by unfold node; omega,
      show node B v 0 = (v+1)*B-1 by rfl] at mid
  exact (first.join mid).relax (by omega)

/-- Both pointers on the actual line of vertices suffice under the two
local layout invariants. A prefix of the last block also works. -/
theorem two_pointers (layout : Layout jump L J D blocks) (hL : 0 < L)
    (hB : B = J*L) (pos : 0 < B) (tree : Tree jump c B (blocks-1)) (hc : StrictMono c)
    (under : ∀ i < blocks-1, c i < 2^B) (le : y ≤ x) (hx : x < blocks*B) :
    Route jump x y (B+2*(4*L+4*D)+1) := by
  have hu := (Nat.div_lt_iff_lt_mul pos).2 hx
  have hv := Nat.div_le_div_right (c:=B) le
  have xu := Nat.div_mul_le_self x B
  have yv := Nat.div_mul_le_self y B
  have ux := (Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_succ_self (x/B))
  have vy := (Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_succ_self (y/B))
  rcases hv.eq_or_lt with h | h
  · rw [h] at yv
    exact (block_route layout hL hB hu yv le ux).relax (by omega)
  have initial := block_route layout hL hB hu le_rfl xu ux
  have mid := outer tree hc under pos hu h
  change y < (y/B+1)*B at vy
  have last := block_route layout hL hB (h.trans hu) yv
    (show y ≤ (y/B+1)*B-1 by omega) (Nat.sub_lt (Nat.zero_lt_of_lt vy) Nat.one_pos)
  exact ((initial.join mid).join last).relax (by omega)

end ExpressPath

#print axioms ExpressPath.Layout
#print axioms ExpressPath.block_route
#print axioms ExpressPath.two_pointers
