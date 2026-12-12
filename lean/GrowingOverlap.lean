import GrowingPrivate

/-! Two distinct private sites can charge a common voter only at distinct large levels. -/
noncomputable section
namespace MovingCenters.Incremental
open Finset
open scoped Classical

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {N C E G P Q T A : Finset X} {U V : Finset (Finset X)} {x z : X} {h b q k e i : ℕ}


variable {L : Layers X} {c : X} {H : Finset X} {j : ℕ}

theorem SmallBill.ordered (a : SmallBill B N h e U C c G)
    (d : SmallBill B N h e U C z H) (pack : Separate N (2^e) U)
    (hz : z ∈ C) (mt : Meets G H) (le : B.radius H ≤ B.radius G) : z = c := by
  obtain ⟨⟨_,_,sp⟩,P,hp,px,pc⟩ := a
  obtain ⟨_,Q,hq,qx,qc⟩ := d
  have hit := sp.overlap (pack.sub _ hp) (pack.sub _ hq) (pack.size _ hp) (pack.size _ hq)
    (by linarith only [px.meet.distance B,px.rad,B.nonneg G])
    (by linarith only [D.tri (B.site G) (B.site H) (B.site Q),mt.distance B,
       qx.meet.distance B,qx.rad,le])
  have eq : P = Q := Classical.byContradiction (fun ne => pack.apart _ hp _ hq ne hit)
  subst Q
  exact pc.forces hz qc.near

theorem SmallBill.higher (a : SmallBill B N h e U C c G)
    (hc : c ∈ C) (mt : Meets G T) (sub : T ⊆ N) (size : 2 * 2^e ≤ T.card)
    (p : Sole B C z T 11) : c = z := by
  obtain ⟨⟨_,_,sp⟩,P,_,px,pc⟩ := a
  rcases le_or_gt (B.radius T) (11/5 * B.radius G) with le|gt
  · exfalso
    apply sp T sub size
    intro i hi
    linarith only [D.tri (B.site G) (B.site T) i,mt.distance B,le,B.bound T i hi]
  apply p.forces hc
  linarith only [gt,D.tri (B.site T) (B.site G) (B.site P),
    D.tri (B.site T) (B.site P) c,mt.rev.distance B,px.meet.distance B,px.rad,
    pc.near,B.nonneg G]

theorem MidBill.higher (a : MidBill B L e C c G)
    (hc : c ∈ C) (mt : Meets G T) (hi : e+2 ≤ i) (ht : T ∈ L i)
    (p : Sole B C z T 11) : c = z := by
  apply p.forces hc
  linarith only [a.1.2 i hi T ht,mt.distance B,mt.rev.distance B,
    D.tri (B.site T) (B.site G) c,a.2.near]

theorem Separate.private_equal (s : Separate N q U)
    (g : G ∈ U) (t : T ∈ U) (hc : c ∈ C) (mt : Meets G T)
    (p : Sole B C c G 11) (w : Sole B C z T 11) : c = z := by
  have eq : G = T := Classical.byContradiction (fun ne => s.apart _ g _ t ne mt)
  subst T
  exact w.forces hc p.near

theorem Ready.higher_size (s : Ready B N h e L U) (hi : e+1 ≤ i) (ht : T ∈ L i) :
    2 * 2^e ≤ T.card := by
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans ((s.layer i).pack.size T ht)

theorem Ticket.first {o : Option ℕ} (a : Ticket B N h e L U C c G none)
    (d : Ticket B N h e L U C z T o) (s : Ready B N h e L U)
    (hc : c ∈ C) (hz : z ∈ C) (mt : Meets G T) : c = z := by
  cases o with
  | none =>
    change SmallBill B N h e U C z T ∨ MidBill B L e C z T at d
    rcases a with g|g <;> rcases d with t|t
    · rcases le_total (B.radius G) (B.radius T) with le|le
      · exact t.ordered g s.base hc mt.rev le
      exact (g.ordered t s.base hz mt le).symm
    · exact g.higher hc mt ((s.layer _).pack.sub _ t.1.1)
        (s.higher_size le_rfl t.1.1) t.2
    · exact (t.higher hz mt.rev ((s.layer _).pack.sub _ g.1.1)
        (s.higher_size le_rfl g.1.1) g.2).symm
    · exact (s.layer _).pack.private_equal g.1.1 t.1.1 hc mt g.2 t.2
  | some i =>
    change T ∈ L (e+2+i) ∧ Sole B C z T 11 at d
    rcases a with g|g
    · exact g.higher hc mt ((s.layer _).pack.sub _ d.1)
        (s.higher_size (by omega : e+1 ≤ e+2+i) d.1) d.2
    exact g.higher hc mt (by omega : e+2 ≤ e+2+i) d.1 d.2

theorem Ticket.same (a : Ticket B N h e L U C c G (some i))
    (d : Ticket B N h e L U C z T (some i)) (s : Ready B N h e L U)
    (hc : c ∈ C) (mt : Meets G T) : c = z := by
  change G ∈ L (e+2+i) ∧ Sole B C c G 11 at a
  change T ∈ L (e+2+i) ∧ Sole B C z T 11 at d
  exact (s.layer _).pack.private_equal a.1 d.1 hc mt a.2 d.2

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.SmallBill.ordered
#print axioms MovingCenters.Incremental.SmallBill.higher
#print axioms MovingCenters.Incremental.MidBill.higher
#print axioms MovingCenters.Incremental.Separate.private_equal
#print axioms MovingCenters.Incremental.Ready.higher_size
#print axioms MovingCenters.Incremental.Ticket.first
#print axioms MovingCenters.Incremental.Ticket.same
