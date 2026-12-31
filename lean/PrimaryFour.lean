import PrimaryClosure

/-!
# The rank-three obstruction

Four points suffice. The movement of the first determines the fourth.
The construction uses only the positive words in that permutation and
a single transformation, even if the ambient group is infinite.
-/

namespace PrimaryTrans

variable {X : Type} {G : Family X} {g t : X → X} {a b c d : X}

private theorem two_moves (ab : a ≠ b) (hg : G g)
    (image : ∀ p, t p = a ∨ t p = b ∨ t p = c)
    (ta : t a = a) (tb : t b = a) (tc : t c = b) (td : t d = c)
    (ga : g a = d)
    (turn : (t (g b) = a ∧ t (g c) = b) ∨ (t (g b) = b ∧ t (g c) = a)) :
    ¬ Good G := by
  let h := g ⋆ₚ t
  let e := (h ⋆ₚ h ⋆ₚ h) ⋆ₚ (h ⋆ₚ h ⋆ₚ h)
  have wh : Word G t h := Word.append (.perm hg) .letter
  have we : Word G t e := ((wh.append wh).append wh).append ((wh.append wh).append wh)
  have ha : h a = c := (congrArg t ga).trans td
  change (h b = a ∧ h c = b) ∨ (h b = b ∧ h c = a) at turn
  have fixe : e a = a ∧ e b = b ∧ e c = c := by
    rcases turn with ⟨hb,hc⟩ | ⟨hb,hc⟩ <;>
      change h (h (h (h (h (h a))))) = a ∧ h (h (h (h (h (h b))))) = b ∧
        h (h (h (h (h (h c))))) = c <;> simp only [ha,hb,hc,and_self]
  have te : t ⋆ₚ e = t := by
    funext p
    change e (t p) = t p
    rcases image p with p' | p' | p' <;> rw [p']
    · exact fixe.1
    · exact fixe.2.1
    · exact fixe.2.2
  let y := e ⋆ₚ t
  let f := (y ⋆ₚ h) ⋆ₚ (y ⋆ₚ h)
  have wy : Word G t y := we.append .letter
  have wf : Word G t f := (wy.append wh).append (wy.append wh)
  have ya : y a = a := (congrArg t fixe.1).trans ta
  have yb : y b = a := (congrArg t fixe.2.1).trans tb
  have yc : y c = b := (congrArg t fixe.2.2).trans tc
  have rangeY (p : X) : y p = a ∨ y p = b := by
    have hmem : ∀ q, h q = a ∨ h q = b ∨ h q = c := fun q => image (g q)
    have hp : e p = a ∨ e p = b ∨ e p = c := hmem (h (h (h (h (h p)))))
    change t (e p) = a ∨ t (e p) = b
    rcases hp with r | r | r <;> simp [r,ta,tb,tc]
  have fy : f ⋆ₚ y = y := by
    funext p
    change y (h (y (h (y p)))) = y p
    rcases rangeY p with r | r <;>
      rcases turn with ⟨hb,_⟩ | ⟨hb,_⟩ <;> simp only [r,ha,hb,ya,yb,yc]
  have tiny : Collapses (y ⋆ₚ f) := by
    intro i j
    have repeated (p : X) : y (y p) = a := by
      rcases rangeY p with r | r
      · exact (congrArg y r).trans ya
      · exact (congrArg y r).trans yb
    change h (y (h (y (y i)))) = h (y (h (y (y j))))
    rw [repeated, repeated]
  intro good
  have xy : Edge G t t y := ⟨t,e,.letter,we,te,rfl⟩
  have yz : Edge G t y (y ⋆ₚ f) := ⟨f,y,wf,wy,fy,rfl⟩
  have contra : t (t a) = t (t d) := (good _ _ _ _ xy yz).square tiny a d
  rw [ta,ta,td,tc] at contra
  exact ab contra

/-- The two spare points receive names b,c. -/
structure Spare (a d b c : X) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  db : d ≠ b
  dc : d ≠ c
  bc : b ≠ c

theorem Spare.swap (p : Spare a d b c) : Spare a d c b :=
  ⟨p.ac,p.ab,p.dc,p.db,Ne.symm p.bc⟩

private theorem covered (p : Spare a d b c) (ad : a ≠ d)
    (hg : G g) (ga : g a = d) (gi : Inj g) (cover : g b = c ∨ g c = c) :
    ¬ Good G := by
  letI := Classical.typeDecidableEq X
  let t : X → X := fun v => if v = d then c else if v = c then b else a
  have bd : g b ≠ d := fun h => p.ab (gi (ga.trans h.symm))
  have cd : g c ≠ d := fun h => p.ac (gi (ga.trans h.symm))
  apply two_moves (t := t) (c := c) p.ab hg _ _ _ _ _ ga
  · rcases cover with r | r
    · have miss : g c ≠ c := fun s => p.bc (gi (r.trans s.symm))
      exact Or.inr ⟨by simp [t,r,Ne.symm p.dc],by simp [t,cd,miss]⟩
    · have miss : g b ≠ c := fun s => p.bc (gi (s.trans r.symm))
      exact Or.inl ⟨by simp [t,bd,miss],by simp [t,r,Ne.symm p.dc]⟩
  · intro v
    by_cases vd : v = d
    · exact Or.inr (Or.inr (ite_eq_left vd))
    by_cases vc : v = c
    · exact Or.inr (Or.inl (by simp only [t,ite_eq_right vd,ite_eq_left vc]))
    · exact Or.inl (by simp only [t,ite_eq_right vd,ite_eq_right vc])
  · simp [t,ad,p.ac]
  · simp [t,Ne.symm p.db,p.bc]
  · simp [t,Ne.symm p.dc]
  · simp [t]

private theorem outside_pair (p : Spare a d b c) (ad : a ≠ d)
    (hg : G g) (ga : g a = d) (gi : Inj g)
    (ba : g b ≠ a) (bb : g b ≠ b) (cc : g c ≠ c) : ¬ Good G := by
  letI := Classical.typeDecidableEq X
  let t : X → X := fun v => if v = d then c else if v = c ∨ v = g b then b else a
  have bd : g b ≠ d := fun h => p.ab (gi (ga.trans h.symm))
  have cd : g c ≠ d := fun h => p.ac (gi (ga.trans h.symm))
  have cb : g c ≠ g b := fun h => p.bc (gi h.symm)
  apply two_moves (t := t) (c := c) p.ab hg _ _ _ _ _ ga
  · exact Or.inr ⟨by simp [t,bd],by simp [t,cd,cc,cb]⟩
  · intro v
    by_cases vd : v = d
    · exact Or.inr (Or.inr (ite_eq_left vd))
    by_cases vc : v = c ∨ v = g b
    · exact Or.inr (Or.inl (by simp only [t,ite_eq_right vd,ite_eq_left vc]))
    · exact Or.inl (by simp only [t,ite_eq_right vd,ite_eq_right vc])
  · simp [t,ad,p.ac,Ne.symm ba]
  · simp [t,Ne.symm p.db,p.bc,Ne.symm bb]
  · simp [t,Ne.symm p.dc]
  · simp [t]

/-- A moving permutation and two other points contradict transitivity. -/
theorem obstruction (H : GroupOn G) (hg : G g)
    (ad : a ≠ g a) (p : Spare a (g a) b c) : ¬ Good G := by
  have gi := H.inj hg
  by_cases cc : g c = c
  · exact covered p ad hg rfl gi (.inr cc)
  by_cases bb : g b = b
  · exact covered p.swap ad hg rfl gi (.inr bb)
  by_cases ba : g b = a
  · have ca : g c ≠ a := fun e => p.bc (gi (ba.trans e.symm))
    exact outside_pair p.swap ad hg rfl gi ca cc bb
  exact outside_pair p ad hg rfl gi ba bb cc

end PrimaryTrans
