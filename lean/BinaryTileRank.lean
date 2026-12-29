import BinaryTileShear

/-! Quadratics with disjoint nonzero loci. In polar rank at least
six, the first forces the second to vanish identically. -/

namespace BinaryTile

variable {V : Type} [AddCommGroup V] {F G : Form V} {x u : V}

theorem vanish_on_edge (h : ∀ z, F.q z = 1 → G.q z = 0) (hx : F.q x = 0)
    (hu : F.q u = 1) (b : F.b x u = 0) : G.q x + G.b x u = 0 := by
  have e : F.q (x+u) = 1 := by rw [F.quad,hx,hu,b,zero_add,add_zero]
  have r := h (x+u) e
  rw [G.quad,h u hu,add_zero] at r
  exact r

theorem disjoint_quadratics (hF : RankSix F) (h : ∀ z, F.q z = 1 → G.q z = 0)
    (x : V) : G.q x = 0 := by
  rcases cases_bit (F.q x) with hx|hx
  · obtain ⟨a,b,ha,hb,qa,qb,qab⟩ := triangle hF x
    have ra := vanish_on_edge h hx qa ha
    have rb := vanish_on_edge h hx qb hb
    have rab := vanish_on_edge h hx qab (by rw [F.plus,ha,hb,zero_add])
    have eq : G.b x a = G.b x b := add_left_cancel (ra.trans rb.symm)
    rw [G.plus,eq,twice_bit,add_zero] at rab
    exact rab
  · exact h x hx


end BinaryTile
