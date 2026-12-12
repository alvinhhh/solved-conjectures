import InverseTree
import InverseProfiles
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Strict improvement away from caterpillars. -/

section
/-! Moving the children of a deepest nonleaf to the right endpoint. -/
namespace InverseIndex
open TreeIndex Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Profile V} {s : ℕ → V}

private structure Shift (P : Profile V) (s : ℕ → V) where
  p : V → V
  x : V
  u : V
  y : V
  hs : P.Shape s
  hp : P.Route s p
  hc : P.Counts p
  hmax : ∀ v, P.t v ≤ P.t y
  hy : 2 ≤ P.t y
  hx : p y = x
  hu : s P.D = u

namespace Shift
variable (a : Shift P s)

private def bunch : Finset V := univ.filter fun w => P.t w ≠ 0 ∧ a.p w = a.x

private theorem mem {v : V} : v ∈ a.bunch ↔ P.t v ≠ 0 ∧ a.p v = a.x := by
  simp [bunch]

private theorem y_mem : a.y ∈ a.bunch :=
  a.mem.mpr ⟨by have := a.hy; omega, a.hx⟩

private theorem base_u : P.i a.u = P.D ∧ P.t a.u = 0 := by
  rw [← a.hu]
  exact a.hs.base P.D le_rfl

private theorem link : P.i a.x = P.i a.y ∧ P.t a.x + 1 = P.t a.y := by
  rw [← a.hx]
  exact a.hp.branch a.y (a.mem.mp a.y_mem).1

private theorem level {v : V} (hv : v ∈ a.bunch) : P.t v = P.t a.y := by
  obtain ⟨ht, hp⟩ := a.mem.mp hv
  have h := (a.hp.branch v ht).2
  rw [hp] at h
  exact h.symm.trans a.link.2

private theorem parent_out {v : V} (hv : P.t v ≠ 0) : a.p v ∉ a.bunch := by
  intro h
  have := a.level h
  have := (a.hp.branch v hv).2
  have := a.hmax v
  omega

private theorem u_out : a.u ∉ a.bunch := fun h => (a.mem.mp h).1 a.base_u.2

private theorem x_out : a.x ∉ a.bunch := by
  intro h
  have := a.level h
  have := a.link.2
  omega

private theorem x_high : P.t a.x ≠ 0 := by
  have := a.hy
  have := a.link.2
  omega

private theorem xu : a.x ≠ a.u := by
  intro h
  exact a.x_high (h ▸ a.base_u.2)

private theorem no_u {v : V} (hv : P.t v ≠ 0) : a.p v ≠ a.u := by
  intro h
  have hi := (a.hp.branch v hv).1
  rw [h, a.base_u.1] at hi
  have := (a.hs.bounds v).2
  omega

private def path (j : ℕ) := if j = P.D+1 then a.y else s j
private def parent (v : V) := if v ∈ a.bunch then a.u else a.p v
private def col (v : V) := if v ∈ a.bunch then (if v = a.y then P.D+1 else P.D) else P.i v
private def lev (v : V) := if v ∈ a.bunch then (if v = a.y then 0 else 1) else P.t v

private def Q : Profile V where
  D := P.D + 1
  i := a.col
  t := a.lev
  c := fun v => (univ.filter fun w => a.lev w ≠ 0 ∧ a.parent w = v).card

private theorem shape : a.Q.Shape a.path := by
  change (Profile.mk _ _ _ _).Shape _
  constructor
  · exact Nat.succ_pos _
  · intro j hj
    change j ≤ P.D+1 at hj
    by_cases he : j = P.D+1
    · subst j
      simp [path, col, lev, a.y_mem]
    · obtain ⟨hi, ht⟩ := a.hs.base j (by omega)
      have hout : s j ∉ a.bunch := fun h => (a.mem.mp h).1 ht
      simp [path, he, col, lev, hout, hi, ht]
  · intro v hv
    change a.lev v = 0 at hv
    by_cases hb : v ∈ a.bunch
    · by_cases hy : v = a.y
      · subst v
        simp [path, col, a.y_mem]
      · simp [lev, hb, hy] at hv
    · have hi := (a.hs.bounds v).2
      have hD : P.i v ≠ P.D+1 := by omega
      simp only [lev, ite_eq_right hb] at hv
      simpa only [path, col, ite_eq_right hb, ite_eq_right hD] using a.hs.unique v hv
  · intro v
    by_cases hb : v ∈ a.bunch
    · have := a.hs.pos
      by_cases hy : v = a.y <;> simp [col, lev, hb, hy, a.y_mem]
      omega
    · have := a.hs.bounds v
      simp only [col, lev, ite_eq_right hb]
      omega

private theorem route : a.Q.Route a.path a.parent := by
  constructor
  · intro v hv
    change a.lev v = 0 at hv
    by_cases hb : v ∈ a.bunch
    · by_cases hy : v = a.y
      · subst v
        simp [Q, path, col, parent, a.y_mem, a.hu]
      · simp [lev, hb, hy] at hv
    · have hi := (a.hs.bounds v).2
      have hD : P.i v - 1 ≠ P.D+1 := by omega
      simp only [lev, ite_eq_right hb] at hv
      simpa only [Q, path, col, parent, ite_eq_right hb, ite_eq_right hD] using a.hp.path v hv
  · intro v hv
    change a.lev v ≠ 0 at hv
    by_cases hb : v ∈ a.bunch
    · have hy : v ≠ a.y := by
        intro h
        subst v
        simp [lev, a.y_mem] at hv
      simp [Q, parent, col, lev, hb, hy, a.u_out, a.base_u]
    · simp only [lev, ite_eq_right hb] at hv
      simpa only [Q, parent, col, lev, ite_eq_right hb, ite_eq_right (a.parent_out hv)]
        using a.hp.branch v hv

private theorem deg_u : P.deg a.u = 1 := by
  have he : (univ.filter fun v => P.t v ≠ 0 ∧ a.p v = a.u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨ht, hp⟩ := (mem_filter.mp hv).2
    exact a.no_u ht hp
  simp [Profile.deg, ← a.hc a.u, he, a.base_u]

private theorem deg_y : P.deg a.y = 1 := by
  have he : (univ.filter fun v => P.t v ≠ 0 ∧ a.p v = a.y) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨ht, hp⟩ := (mem_filter.mp hv).2
    exact a.parent_out ht (hp.symm ▸ a.y_mem)
  simp [Profile.deg, ← a.hc a.y, he, (a.mem.mp a.y_mem).1]

private theorem deg_x : P.deg a.x = 1 + a.bunch.card := by
  simp [Profile.deg, a.x_high, bunch, ← a.hc a.x]

private theorem new_deg_x : a.Q.deg a.x = 1 := by
  have he : (univ.filter fun v => a.lev v ≠ 0 ∧ a.parent v = a.x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨ht, hp⟩ := (mem_filter.mp hv).2
    by_cases hb : v ∈ a.bunch
    · simp [parent, hb, Ne.symm a.xu] at hp
    · simp only [lev, parent, ite_eq_right hb] at ht hp
      exact hb (a.mem.mpr ⟨ht, hp⟩)
  have ht : a.lev a.x ≠ 0 := by simpa only [lev, ite_eq_right a.x_out] using a.x_high
  simp only [Profile.deg, Q, he, ht, false_and, ite_false, card_empty, add_zero]

private theorem new_deg_u : a.Q.deg a.u = P.deg a.x := by
  have he : (univ.filter fun v => a.lev v ≠ 0 ∧ a.parent v = a.u) = a.bunch.erase a.y := by
    ext v
    by_cases hb : v ∈ a.bunch
    · by_cases hy : v = a.y <;> simp [parent, lev, hb, hy, a.y_mem]
    · rw [Finset.mem_filter, mem_erase]
      simp only [mem_univ, true_and, lev, parent, hb, ite_false, and_false]
      exact iff_false_intro (fun h => a.no_u h.1 h.2)
  have hi : a.col a.u = P.D := by simp [col, a.u_out, a.base_u]
  have ht : a.lev a.u = 0 := by simp [lev, a.u_out, a.base_u]
  have hpos := card_pos.mpr (show a.bunch.Nonempty from ⟨a.y, a.y_mem⟩)
  rw [a.deg_x]
  simp only [Profile.deg, Q, he, hi, ht, a.hs.pos, Nat.lt_succ_self, and_self,
    ite_true, card_erase_of_mem a.y_mem]
  omega

private theorem same_count {v : V} (hx : v ≠ a.x) (hu : v ≠ a.u) : a.Q.c v = P.c v := by
  rw [← a.hc v]
  apply congrArg Finset.card
  apply filter_congr
  intro w _
  by_cases hb : w ∈ a.bunch
  · simp [parent, hb, (a.mem.mp hb).2, Ne.symm hx, Ne.symm hu]
  · simp [parent, lev, hb]

private theorem same_deg (v : V) (hx : v ≠ a.x) (hu : v ≠ a.u) : a.Q.deg v = P.deg v := by
  unfold Profile.deg
  rw [a.same_count hx hu]
  by_cases hb : v ∈ a.bunch
  · have ht := (a.mem.mp hb).1
    by_cases hy : v = a.y
    · simp only [Q, col, lev, ite_eq_left hb, ite_eq_left hy, lt_self_iff_false,
        and_false, ite_false, ht, false_and]
    · simp [Q, col, lev, hb, hy, ht]
  · have hi : P.i v < P.D := by
      have := (a.hs.bounds v).2
      by_contra h
      have he := a.hs.unique v (by omega)
      rw [show P.i v = P.D by omega, a.hu] at he
      exact hu he
    simp only [Q, col, lev, ite_eq_right hb, hi, Nat.lt_succ_of_lt hi]

private theorem fits {Δ : ℕ} (hf : P.Fits Δ) : a.Q.Fits Δ := by
  refine ⟨⟨a.path, a.shape⟩, Profile.balanced_of_route a.route (fun _ => rfl), ?_, ?_⟩
  · intro v
    by_cases hx : v = a.x
    · rw [hx, a.new_deg_x, ← a.deg_u]
      exact hf.2.2.1 _
    by_cases hu : v = a.u
    · rw [hu, a.new_deg_u]
      exact hf.2.2.1 _
    rw [a.same_deg v hx hu]
    exact hf.2.2.1 _
  · obtain ⟨v, hv⟩ := hf.2.2.2
    by_cases hx : v = a.x
    · exact ⟨a.u, a.new_deg_u.trans (hx ▸ hv)⟩
    by_cases hu : v = a.u
    · exact ⟨a.x, a.new_deg_x.trans (a.deg_u.symm.trans (hu ▸ hv))⟩
    exact ⟨v, (a.same_deg v hx hu).trans hv⟩

include a in
private theorem ecc_le (v : V) : P.ecc v ≤ P.D := by
  have := a.hs.bounds v
  unfold Profile.ecc Profile.left Profile.right
  omega

private theorem ecc_link : P.ecc a.y = P.ecc a.x + 1 := by
  obtain ⟨hi, ht⟩ := a.link
  unfold Profile.ecc Profile.left Profile.right
  rw [hi, ← ht]
  omega

private theorem ecc_u : P.ecc a.u = P.D := by
  simp [Profile.ecc, Profile.left, Profile.right, a.base_u]

private theorem new_ecc_y : a.Q.ecc a.y = P.D+1 := by
  simp [Profile.ecc, Profile.left, Profile.right, Q, col, lev, a.y_mem]

private theorem mono (v : V) : P.ecc v ≤ a.Q.ecc v := by
  by_cases hb : v ∈ a.bunch
  · apply (a.ecc_le v).trans
    by_cases hy : v = a.y
    · rw [hy, a.new_ecc_y]
      omega
    · simp only [Profile.ecc, Profile.left, Profile.right, Q, col, lev,
        ite_eq_left hb, ite_eq_right hy]
      omega
  · simp only [Profile.ecc, Profile.left, Profile.right, Q, col, lev, ite_eq_right hb]
    omega

end Shift

theorem move_leaves {V : Type*} [Fintype V] [DecidableEq V] {P : Profile V}
    {s : ℕ → V} {Δ : ℕ} (hf : P.Fits Δ) (hs : P.Shape s) (hn : ¬ Caterpillar P) :
    ∃ (Q : Profile V) (x u y : V), Q.Fits Δ ∧ x ≠ u ∧ y ≠ x ∧ y ≠ u ∧
      P.deg u = 1 ∧ 2 ≤ P.deg x ∧ P.deg y = 1 ∧ Q.deg u = P.deg x ∧ Q.deg x = 1 ∧
      (∀ v, v ≠ x → v ≠ u → Q.deg v = P.deg v) ∧ P.ecc u = P.D ∧
      P.ecc y = P.ecc x + 1 ∧ P.ecc y ≤ P.D ∧ Q.ecc y = P.D+1 ∧
      ∀ v, P.ecc v ≤ Q.ecc v := by
  obtain ⟨p, hp, hc⟩ := (P.balanced_iff_route s).mp hf.2.1
  obtain ⟨y, _, hmax⟩ := exists_max_image univ P.t (show (univ : Finset V).Nonempty
    from ⟨s 0, mem_univ _⟩)
  have hy : 2 ≤ P.t y := by
    by_contra h
    exact hn (fun v => (hmax v (mem_univ _)).trans (by omega))
  let a : Shift P s := ⟨p, p y, s P.D, y, hs, hp, hc, fun v => hmax v (mem_univ _),
    hy, rfl, rfl⟩
  refine ⟨a.Q, a.x, a.u, a.y, a.fits hf, a.xu, ?_, ?_, a.deg_u, ?_, a.deg_y,
    a.new_deg_u, a.new_deg_x, a.same_deg, a.ecc_u, a.ecc_link, a.ecc_le _, a.new_ecc_y, a.mono⟩
  · intro h
    exact a.x_out (h ▸ a.y_mem)
  · intro h
    exact a.u_out (h ▸ a.y_mem)
  · rw [a.deg_x]
    have := card_pos.mpr (show a.bunch.Nonempty from ⟨a.y, a.y_mem⟩)
    omega

end InverseIndex
end

section
/-! Strict improvement when a vertex lies at distance at least two from the spine. -/
namespace InverseIndex
open TreeIndex Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Profile V}

private theorem index_of_data (hd : DataOf G P) :
    index G = ∑ v, (P.ecc v : ℚ) / (P.deg v : ℚ) := by
  unfold index
  exact sum_congr rfl fun v _ => by rw [hd.2.1 v, hd.2.2 v]

/-- An endpoint can receive a deepest family of leaves. The two changed
degrees are exchanged, and just one of the moved leaves pays for the exchange. -/
theorem winner_cat {Δ : ℕ} (hw : Winner G Δ) (hf : P.Fits Δ)
    (hd : DataOf G P) : Caterpillar P := by
  classical
  by_contra hn
  obtain ⟨s, hs⟩ := hf.1
  obtain ⟨Q, x, u, y, hQ, hxu, hyx, hyu, hpu, hpx, hpy, hqu, hqx, ho, heu, hey, hle,
    hey', hmono⟩ := move_leaves hf hs hn
  obtain ⟨H, hH, dH⟩ := realize_profile hQ
  apply (hw.2 H hH).not_gt
  rw [index_of_data hd, index_of_data dH]
  let S : Finset V := {y,x,u}
  rw [← sum_add_sum_compl S (fun v => (P.ecc v : ℚ) / (P.deg v : ℚ)),
    ← sum_add_sum_compl S (fun v => (Q.ecc v : ℚ) / (Q.deg v : ℚ))]
  apply add_lt_add_of_lt_of_le
  · have hyd : Q.deg y = 1 := (ho y hyx hyu).trans hpy
    have hy : y ∉ ({x,u} : Finset V) := by simp [hyx, hyu]
    have hx : x ∉ ({u} : Finset V) := by simp [hxu]
    simp only [S, sum_insert hy, sum_insert hx, sum_singleton, hpu, hpy, hyd, hqu, hqx,
      heu, hey, hey', Nat.cast_add, Nat.cast_one, div_one]
    have hdx : 0 < (P.deg x : ℚ) := by exact_mod_cast (show 0 < P.deg x by omega)
    have hstrict : (P.ecc x : ℚ) < (P.D : ℚ) := by
      exact_mod_cast (show P.ecc x < P.D by omega)
    have hdiff := div_pos (sub_pos.mpr hstrict) hdx
    rw [sub_div] at hdiff
    have hx' : (P.ecc x : ℚ) ≤ Q.ecc x := Nat.cast_le.mpr (hmono x)
    have hu : (P.D : ℚ) ≤ Q.ecc u := Nat.cast_le.mpr (heu ▸ hmono u)
    have hu' := div_le_div_of_nonneg_right hu hdx.le
    linarith
  · apply sum_le_sum
    intro v hv
    have h : v ≠ y ∧ v ≠ x ∧ v ≠ u := by simpa [S] using hv
    rw [ho v h.2.1 h.2.2]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hmono v)) (Nat.cast_nonneg _)

end InverseIndex
end
