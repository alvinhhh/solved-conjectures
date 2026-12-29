import WalkMixing
import WalkFinite

/-! The finite certificate yields an attained extremum and a structural
conclusion for every minimizer. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {F : Graph α} {k n m : ℕ} {ε : ℝ}

namespace Mix7

theorem sub_bound (e : F.Mix7 k ε) (h : F.Seven) (hc : F.Connected)
    (hn : F.V.card = n) (hn' : 1 ≤ n) (hm : 21*n = 2*m) :
    F.subdivide.Within F.subdivide.mean (104*(n:ℝ)/5 + 117*ε*(n:ℝ)/8) := by
  have i := relabel_copy F
  have σ := canonical_subdivision F
  have he : F.subdivide.mass F.subdivide.V = 2*m := by
    rw [σ.volume,i.volume,h.volume,hn]
    omega
  have ha := i.within hc (e.upper_hit h hc)
  have hb := i.commutes hc (e.commute_hit h hc)
  rw [hn] at ha hb
  have hm' : 21*(n:ℝ) = 2*(m:ℝ) := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  intro x hx y hy
  refine (σ.transfer_bound (i.connected hc) he ha hb x hx y hy).trans (max_le ?_ ?_)
  · linarith only [h1,mul_nonneg e.nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · linarith only [hm']

theorem attainable [Encodable α] (e : F.Mix7 k ε) (h : F.Seven) (hc : F.Connected)
    (hn : F.V.card = n) (hn' : 1 ≤ n) (hm : 21*n = 2*m) :
    ∃ M ∈ Values (8*n) m, M ≤ 104*(n:ℝ)/5 + 117*ε*(n:ℝ)/8 := by
  have i := relabel_copy F
  have σ := canonical_subdivision F
  have he : F.subdivide.mass F.subdivide.V = 2*m := by
    rw [σ.volume,i.volume,h.volume,hn]
    omega
  have ho : F.subdivide.V.card = 8*n := by
    rw [σ.order,i.order,i.volume,h.volume,hn]
    omega
  have hv : F.subdivide.V.Nonempty := card_pos.mp (by omega)
  obtain ⟨M,hp⟩ := peak_exists hv
  refine ⟨M,hp.mem_values (σ.connected (i.connected hc)) ho he,?_⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hp.2
  exact hxy.ge.trans (e.sub_bound h hc hn hn' hm x hx y hy)

theorem minimum [Encodable α] (e : F.Mix7 k ε) (h : F.Seven) (hc : F.Connected)
    (hn : F.V.card = n) (hn' : 1 ≤ n) (hm : 21*n = 2*m) :
    ∃ M, IsLeast (Values (8*n) m) M ∧ M ≤ 104*(n:ℝ)/5 + 117*ε*(n:ℝ)/8 := by
  obtain ⟨b,hb,hb'⟩ := e.attainable h hc hn hn' hm
  obtain ⟨M,hM⟩ := minimum_exists (n := 8*n) (m := m) ⟨b,hb⟩
  exact ⟨M,hM,(hM.2 hb).trans hb'⟩

lemma strict {M : ℝ} (hε : ε ≤ 1/74) (hm : 21*n = 2*m)
    (hu : M ≤ 104*(n:ℝ)/5 + 117*ε*(n:ℝ)/8) : M < 2*(m:ℝ)+1 := by
  have hm' : 21*(n:ℝ) = 2*(m:ℝ) := by exact_mod_cast hm
  have he := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) n)
  linarith only [he,hu,hm',Nat.cast_nonneg (α := ℝ) n]

end Mix7
end WalkExtrema.Graph
