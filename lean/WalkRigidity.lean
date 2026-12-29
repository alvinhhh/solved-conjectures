import WalkDischarge

/-! Equality in the incidence sum forces degree seven at every branch,
and exactly three edges in every run, also for returning runs. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {q : α → α → ℝ}
variable {x y : α}

/-- The local signature of a three-edge subdivision of a 7-regular multigraph. -/
structure RegularRuns (G : Graph α) : Prop where
  short : G.Short
  degrees : ∀ x ∈ G.V, 3 ≤ G.D x → G.D x = 7
  lengths : ∀ x y, y ∈ G.N x → G.runLength x y = 3

private lemma all_tight {S : Finset α} {f g : α → ℝ}
    (h : ∀ x ∈ S, f x ≤ g x) (he : ∑ x ∈ S, f x = ∑ x ∈ S, g x) (hx : x ∈ S) :
    f x = g x := by
  have hh : ∑ v ∈ S.erase x, f v ≤ ∑ v ∈ S.erase x, g v :=
    sum_le_sum fun v hv => h v (mem_erase.mp hv).2
  rw [← add_sum_erase _ _ hx,← add_sum_erase _ g hx] at he
  linarith only [hh,he,h x hx]

private lemma Calibrated.tight (c : G.Calibrated q)
    (he : 21 * G.V.card = 8 * G.mass G.V) (hx : x ∈ G.V) :
    G.received q x = 42 := by
  have he' : 21 * (G.V.card:ℝ) = 8 * (G.mass G.V:ℝ) := by exact_mod_cast he
  apply Eq.symm
  apply all_tight c.vertex_bound _ hx
  rw [sum_const,nsmul_eq_mul,G.received_total]
  linarith only [he']

private lemma Calibrated.central_rigid (c : G.Calibrated q)
    (he : 21 * G.V.card = 8 * G.mass G.V) (hx : x ∈ G.V) (hd : 3 ≤ G.D x)
    (hm : central (G.incoming q x)) :
    G.D x = 7 ∧ ∀ y ∈ G.N x, G.runLength x y = 3 ∧
      central (level (G.runLength x y) (G.baseArm q y x) (G.baseArm q x y)) := by
  have e := central_exact (G.N x) (fun y => q y x) (G.credit q x) hm
    (fun y hy => by
      obtain ⟨a,b,d,_⟩ := c.central_weight hd hm y hy
      exact ⟨a,b,d⟩) (c.tight he hx)
  exact ⟨e.1,fun y hy => (c.central_weight hd hm y hy).2.2.2 (e.2 y hy)⟩

private lemma Calibrated.all_central (c : G.Calibrated q)
    (he : 21 * G.V.card = 8 * G.mass G.V) (hx : x ∈ G.V) (hd : 3 ≤ G.D x) :
    central (G.incoming q x) := by
  by_contra hm
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.N x).card from lt_of_lt_of_le (by decide) hd)
  have hw : 42*q y x/G.incoming q x = G.credit q x y :=
    all_tight (fun z hz => (c.outer_weight hd hm z hz).1)
      ((c.weight_sum hx).trans (c.tight he hx).symm) hy
  have hb := (c.outer_weight hd hm y hy).2 hw
  obtain ⟨u,v,hv,hz,hl,ha,hb'⟩ := c.position (G.flip hy)
    (show 0 < G.runLength y x by unfold runLength; omega)
  rw [G.run_reverse y x] at hl
  have hd' := c.short.zero_branch hv hz
  have ht := (c.at_branch hv hd').2.2
  rw [hl,ha,hb'] at ht
  have hc := (c.central_rigid he (G.mem_of_adj hv) hd' (ht ▸ hb)).2 v hv
  rw [hl,ha,hb',(c.at_branch hy hd).2.2] at hc
  exact hm hc.2

theorem Calibrated.rigidity (c : G.Calibrated q)
    (he : 21 * G.V.card = 8 * G.mass G.V) : G.RegularRuns := by
  have h := fun (u : α) (hu : u ∈ G.V) (hd : 3 ≤ G.D u) =>
    c.central_rigid he hu hd (c.all_central he hu hd)
  refine ⟨c.short,fun u hu hd => (h u hu hd).1,?_⟩
  intro x y hy
  obtain ⟨u,v,hv,hz,hl,_,_⟩ := c.position hy
    (show 0 < G.runLength x y by unfold runLength; omega)
  exact hl.symm.trans ((h u (G.mem_of_adj hv) (c.short.zero_branch hv hz)).2 v hv).1

theorem calibrated_of_bound {m : ℕ} {H : α → α → ℝ} (hd : ∀ v ∈ G.V, 2 ≤ G.D v)
    (hm : G.mass G.V = 2*m) (hl : 12000000 ≤ m) (e : G.Hits H)
    (hw : G.Within H (2*(m:ℝ)+1)) : ∃ q, G.Calibrated q := by
  have hs := short_of_bound hd hm (by omega) e hw
  obtain ⟨q,hq⟩ := hs.fixed_exists
  exact ⟨q,hs,hq,fun _ hv => hq.incoming_bound hs hm hl e hw hv⟩

end WalkExtrema.Graph
