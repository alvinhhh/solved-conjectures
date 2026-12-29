import WalkEmbedding

/-! Quantitative witnesses for the minimum at the density transition. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {F : Graph α}
  {n m : ℕ} {E : ℝ}

def Seven (F : Graph α) : Prop := ∀ v ∈ F.V, F.D v = 7

lemma Seven.volume (h : F.Seven) : F.mass F.V = 7*F.V.card := by
  rw [F.mass_all]
  calc
    _ = ∑ _ ∈ F.V, 7 := sum_congr rfl h
    _ = 7*F.V.card := by simp [mul_comm]

theorem Seven.witness [Encodable α] (h : F.Seven) (hc : F.Connected)
    (hn : F.V.card = n) (hn' : 1 ≤ n) (hm : 21*n = 2*m) (hE : 0 ≤ E)
    (ha : F.Within F.mean (6*(n:ℝ)/5+E)) (hb : F.Commutes (2*(n:ℝ)-E)) :
    ∃ M ∈ Values (8*n) m, M ≤ 104*(n:ℝ)/5+11*E := by
  have e := relabel_copy F
  have σ := canonical_subdivision F
  have hc' := e.connected hc
  have he : F.subdivide.mass F.subdivide.V = 2*m := by
    rw [σ.volume,e.volume,h.volume,hn]
    omega
  have ho : F.subdivide.V.card = 8*n := by
    rw [σ.order,e.order,e.volume,h.volume,hn]
    omega
  have hv : F.subdivide.V.Nonempty := card_pos.mp (by omega)
  obtain ⟨M,hp⟩ := peak_exists hv
  refine ⟨M,hp.mem_values (σ.connected hc') ho he,?_⟩
  have hu := σ.transfer_seven hc' he hm hn' hE (e.within hc ha) (e.commutes hc hb)
  obtain ⟨x,hx,y,hy,hxy⟩ := hp.2
  exact hxy.ge.trans (hu x hx y hy)

theorem Seven.below_star [Encodable α] (h : F.Seven) (hc : F.Connected)
    (hn : F.V.card = n) (hn' : 1 ≤ n) (hm : 21*n = 2*m)
    (ha : F.Within F.mean (6*(n:ℝ)/5+(n:ℝ)/55)) (hb : F.Commutes (2*(n:ℝ)-(n:ℝ)/55)) :
    ∃ M ∈ Values (8*n) m, M < 2*(m:ℝ)+1 := by
  obtain ⟨M,hM,hu⟩ := h.witness hc hn hn' hm (by positivity) ha hb
  refine ⟨M,hM,?_⟩
  have he : 21*(n:ℝ) = 2*(m:ℝ) := by exact_mod_cast hm
  linarith only [hu,he]

end WalkExtrema.Graph
