import WalkReturn
import WalkRepresentation

/-! Short nonbacktracking returns exclude both loops and parallel runs. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {v x z : α} {m : ℕ} {M : ℝ}

private lemma RegularRuns.loop_return (r : G.RegularRuns)
    (hv : G.D v = 7) (hx : x ∈ G.N v) (he : G.endPort v x = v) :
    G.D x = 2 ∧ G.Passage x 1 v x := by
  obtain ⟨y,hy,hux,hNx,hNy,_⟩ := r.port hv hx
  rw [he] at hux hNy
  have e : G.Passage x 0 x y := .start (by simp [hNx])
  have e' := e.inner (show v ∈ G.N y by simp [hNy]) hux.symm (degree_pair hux.symm hNy)
  exact ⟨degree_pair hy.symm hNx,e'.branch hx (G.adj_ne e.last).symm (by omega)⟩

private lemma RegularRuns.double_return (r : G.RegularRuns) (hv : G.D v = 7)
    (hx : x ∈ G.N v) (hz : z ∈ G.N v) (hxz : x ≠ z)
    (he : G.endPort v x = G.endPort v z) :
    G.D x = 2 ∧ G.Passage x 2 v x := by
  obtain ⟨y,hy,hux,hNx,hNy,hu,_⟩ := r.port hv hx
  obtain ⟨w,hw,huz,hNz,hNw,_,_,hw',_⟩ := r.port hv hz
  rw [← he] at huz hNw hw'
  have hyw : y ≠ w := by
    intro h
    have hx' : x ∈ G.N y := by simp [hNy]
    rw [h,hNw,mem_insert,mem_singleton] at hx'
    exact hx'.elim hxz hux.symm
  have e : G.Passage x 0 x y := .start (by simp [hNx])
  have e1 := e.inner (show G.endPort v x ∈ G.N y by simp [hNy])
    hux.symm (degree_pair hux.symm hNy)
  have e2 := e1.branch hw' hyw (by omega)
  have e3 := e2.inner (show z ∈ G.N w by simp [hNw]) huz (degree_pair huz.symm hNw)
  have e4 := e3.inner (show v ∈ G.N z by simp [hNz]) hw (degree_pair hw.symm hNz)
  exact ⟨degree_pair hy.symm hNx,e4.branch hx hxz.symm (by omega)⟩

theorem RegularRuns.simple (r : G.RegularRuns) (hc : G.Connected)
    (hm : G.mass G.V = 2*m) (hl : 12000000 ≤ m) (hp : G.Peak M)
    (hb : M ≤ 2*(m:ℝ)+1) : G.SimplePorts := by
  refine ⟨r,?_,?_⟩
  · intro v hv x hx he
    obtain ⟨hd,he'⟩ := r.loop_return hv hx he
    have h := he'.no_short r hd hc hm hl hp hb
    omega
  · intro v hv x hx z hz he
    by_contra hxz
    obtain ⟨hd,he'⟩ := r.double_return hv hx hz hxz he
    have h := he'.no_short r hd hc hm hl hp hb
    omega

theorem SimplePorts.kernel_count (s : G.SimplePorts) :
    G.mass G.V = 2*G.V.card + 5*s.kernel.V.card := by
  rw [G.mass_all]
  calc
    ∑ v ∈ G.V, G.D v = ∑ v ∈ G.V, (2 + if G.D v = 7 then 5 else 0) := by
      apply sum_congr rfl
      intro v hv
      have h := s.short.many v hv
      by_cases h7 : G.D v = 7
      · simp [h7]
      · have h3 : ¬ 3 ≤ G.D v := fun h3 => h7 (s.degrees v hv h3)
        simp [show G.D v = 2 by omega]
    _ = _ := by
      change _ = 2*G.V.card + 5*(G.V.filter (fun v => G.D v = 7)).card
      rw [sum_add_distrib,← sum_filter]
      simp only [sum_const,smul_eq_mul]
      omega

/-- At equality a graph beating the star value is a three-edge subdivision
of a connected simple seven-regular graph with precisely one eighth the order. -/
theorem boundary_simple (hc : G.Connected) (hm : G.mass G.V = 2*m)
    (hl : 12000000 ≤ m) (ht : 21*G.V.card = 16*m) (hp : G.Peak M)
    (hb : M < 2*(m:ℝ)+1) :
    ∃ (F : Graph α) (p : α → α → α), F.Connected ∧ (∀ v ∈ F.V, F.D v = 7) ∧
      G.V.card = 8*F.V.card ∧ 21*F.V.card = 2*m ∧ ThreeSubdivision G F p := by
  have r := boundary_signature hc hm hl ht
    (fun _ hx _ hy => (hp.1 _ hx _ hy).trans_lt hb)
  have s := r.simple hc hm hl hp hb.le
  have h := s.kernel_count
  exact ⟨s.kernel,s.portVertex,s.kernel_connected hc,s.kernel_degree,by omega,by omega,
    s.representation⟩

end WalkExtrema.Graph
