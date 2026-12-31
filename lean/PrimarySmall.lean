import PrimaryClosure

/-! Product reversals on sets with at most two points. -/

namespace PrimaryTrans

def PairSpace (X : Type) : Prop := ∀ a b c : X, a = b ∨ a = c ∨ b = c

variable {X : Type} {G : Family X} {f g t x y : X → X} {a b : X}

theorem PairSpace.cover (s : PairSpace X) (ab : a ≠ b) (v : X) : v = a ∨ v = b :=
  ((s v a b).imp_right fun h => h.resolve_right ab)

private theorem either_order (s : PairSpace X) (ab : a ≠ b) (ne : f a ≠ f b) :
    f = id ∨ (f a = b ∧ f b = a) := by
  rcases s.cover ab (f a) with fa | fa <;> rcases s.cover ab (f b) with fb | fb
  · exact False.elim (ne (fa.trans fb.symm))
  · left
    funext p
    rcases s.cover ab p with rfl | rfl
    · exact fa
    · exact fb
  · exact Or.inr ⟨fa, fb⟩
  · exact False.elim (ne (fa.trans fb.symm))

theorem PairSpace.full (s : PairSpace X) (H : GroupOn G)
    (hg : G g) (ad : a ≠ g a) : Full G := by
  have gg : g (g a) = a := ((either_order s ad (fun e => ad (H.inj hg e))).resolve_left
    (fun e => ad (congrFun e.symm a))).2
  intro u v uv
  have un : u a ≠ u (g a) := by
    intro e
    exact ad ((uv.1 a).symm.trans ((congrArg v e).trans (uv.1 (g a))))
  rcases either_order s ad un with uid | ⟨ua,ub⟩
  · rw [uid]
    exact H.one
  · have eq : u = g := by
      funext z
      rcases s.cover ad z with e | e
      · rw [e,ua]
      · rw [e,ub,gg]
    exact eq.symm ▸ hg

private theorem commutes (s : PairSpace X) (nf : ¬ Collapses f) (ng : ¬ Collapses g) :
    f ⋆ₚ g = g ⋆ₚ f := by
  have diff : ∃ a b, f a ≠ f b := by
    apply Classical.byContradiction
    intro no
    exact nf fun a b => Classical.byContradiction fun ne => no ⟨a,b,ne⟩
  obtain ⟨a,b,ne⟩ := diff
  have ab : a ≠ b := fun e => ne (congrArg f e)
  have ne' : g a ≠ g b := by
    intro e
    have same (z : X) : g z = g a := by
      rcases s.cover ab z with r | r
      · rw [r]
      · rw [r,e]
    exact ng fun i j => (same i).trans (same j).symm
  rcases either_order s ab ne with rfl | ⟨fa, fb⟩
  · rfl
  rcases either_order s ab ne' with rfl | ⟨ga, gb⟩
  · rfl
  have eq : f = g := by
    funext z
    rcases s.cover ab z with r | r
    · rw [r,fa,ga]
    · rw [r,fb,gb]
  rw [eq]

private theorem short_edge (s : PairSpace X) (h : Edge G t x y) (nx : ¬ Collapses x) :
    x = y := by
  obtain ⟨u,v,_,_,rfl,rfl⟩ := h
  exact commutes s (fun e => nx fun i j => congrArg v (e i j))
    (fun e => nx fun i j => e (u i) (u j))

theorem PairSpace.good (G : Family X) (s : PairSpace X) : Good G := by
  intro t x y z xy yz
  by_cases nx : Collapses x
  · by_cases nz : Collapses z
    · exact ⟨z,x,yz.flip.member,xy.member,funext fun i => nx (z i) i,
        funext fun i => nz (x i) i⟩
    · rw [short_edge s yz.flip nz]
      exact xy
  · rw [short_edge s xy nx]
    exact yz

end PrimaryTrans
