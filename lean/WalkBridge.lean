import WalkInterpolation

/-! Quantitative transfer from hitting and commute times on the kernel. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G F : Graph α} {p : α → α → α}
  {m n : ℕ} {A B E : ℝ} {t x : α}

def Commutes (F : Graph α) (B : ℝ) : Prop :=
  ∀ u v, v ∈ F.N u → B ≤ F.mean u v + F.mean v u

namespace ThreeSubdivision

lemma interior_bound (σ : G.ThreeSubdivision F p) (hc : G.Connected)
    (hm : G.mass G.V = 2*m) (ht : t ∈ G.V)
    (ha : ∀ v ∈ F.V, G.mean v t ≤ A) (hx : x ∈ G.V) :
    G.mean x t ≤ A+2 := by
  rcases σ.cover x hx with hx' | ⟨u,v,hv,rfl⟩
  · linarith only [ha x hx']
  rw [σ.mean_internal hc hm ht hv]
  split_ifs <;>
    linarith only [ha u (F.mem_of_adj hv),ha v (F.sub u hv),Nat.cast_nonneg (α := ℝ) m]

theorem transfer_bound (σ : G.ThreeSubdivision F p) (hf : F.Connected)
    (hm : G.mass G.V = 2*m) (ha : F.Within F.mean A) (hb : F.Commutes B) :
    G.Within G.mean (max (9*A+2) (9*A+4*(m:ℝ)/3-2*B)) := by
  intro x hx t ht
  rcases σ.cover t ht with ht' | ⟨u,v,hv,rfl⟩
  · refine le_trans ?_ (le_max_left _ _)
    apply σ.interior_bound (σ.connected hf) hm ht _ hx
    intro z hz
    rw [σ.hit_branch hf hm hz ht']
    linarith only [ha z hz t ht']
  · refine le_trans ?_ (le_max_right _ _)
    have h (z : α) (hz : z ∈ F.V) :
        G.mean z (p u v) ≤ 9*A+4*(m:ℝ)/3-2*B-2 := by
      rw [σ.hit_port hf hm hz hv]
      linarith only [ha z hz u (F.mem_of_adj hv),ha z hz v (F.sub u hv),hb u v hv]
    linarith only [σ.interior_bound (σ.connected hf) hm ht h hx]

theorem transfer_seven (σ : G.ThreeSubdivision F p) (hf : F.Connected)
    (hm : G.mass G.V = 2*m) (he : 21*n = 2*m) (hn : 1 ≤ n) (hE : 0 ≤ E)
    (ha : F.Within F.mean (6*(n:ℝ)/5+E)) (hb : F.Commutes (2*(n:ℝ)-E)) :
    G.Within G.mean (104*(n:ℝ)/5+11*E) := by
  have hr : 21*(n:ℝ) = 2*(m:ℝ) := by exact_mod_cast he
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  intro x hx t ht
  refine (σ.transfer_bound hf hm ha hb x hx t ht).trans (max_le ?_ ?_)
  · linarith only [hn',hE]
  · linarith only [hr]

end ThreeSubdivision
end WalkExtrema.Graph
