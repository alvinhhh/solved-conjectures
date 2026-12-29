import TightGraph
import TightCoset
import TightSquares

/-! Degree restrictions and the geometry of every endpoint realization. -/

namespace TightCayley

variable {V H : Type} {G : V → V → Prop} {k d : ℕ}

/-- Four edges forming a square must have a collapsed diagonal.
This excludes ordinary four-cycles, even those with chords. -/
def NoSquare (G : V → V → Prop) : Prop :=
  ∀ {x y z w}, G x y → G x z → G y w → G z w → x = w ∨ y = z

theorem Labels.square_free {P : Pattern V (Fin d)} (h : Labels G P)
    (hs : NoSquare G) : P.SquareFree := by
  intro x y z w s t a b xy xz yw zw
  exact hs ((h x y).mpr ⟨s,xy⟩) ((h x z).mpr ⟨t,xz⟩)
    ((h y w).mpr ⟨a,yw⟩) ((h z w).mpr ⟨b,zw⟩)

variable [Fintype V]

namespace Embedding

variable [AddCommGroup H] [Fintype H] (E : Embedding G d H)

theorem independent (hr : Regular G k)
    (eq : (Fintype.card H - Fintype.card V) * d = Fintype.card V * (d-k)) :
    E.layout.Boundary := by
  have lab : Labels G E.pattern := E.induced
  apply (E.layout.boundary_iff (lab.regular hr)).mpr
  simpa only [Fintype.card_fin] using eq

theorem size_bound (gt : Fintype.card V < Fintype.card H) (hb : E.layout.Boundary) :
    d ≤ Fintype.card V := by
  classical
  obtain ⟨w,hw⟩ : ∃ w, ¬∃ x, E.vertex x = w := by
    by_contra bad
    exact gt.not_ge (Fintype.card_le_of_surjective E.vertex fun w =>
      Classical.byContradiction (fun hn => bad ⟨w,hn⟩))
  let f (s : Fin d) := Classical.choose (hb w hw s)
  have hf (s : Fin d) : E.layout.pos (f s) = w + E.layout.dir s :=
    Classical.choose_spec (hb w hw s)
  have inj : Function.Injective f := by
    intro s t h
    have e := hf s
    rw [h,hf t] at e
    exact E.layout.dir_inj (add_left_cancel e.symm)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem omitted_coset [Nonempty V] (hc : Connected G) (hr : Regular G k)
    (hk : 0 < k) (hd : d = 2*k)
    (eq : (Fintype.card H - Fintype.card V) * d = Fintype.card V * (d-k)) :
    ∃ (χ : H →+ Fin 3) (r : Fin 3), Function.Surjective χ ∧
      ∀ w, (¬∃ v, E.vertex v = w) ↔ χ w = r := by
  have lab : Labels G E.pattern := E.induced
  exact E.layout.even_or_odd (lab.connected hc) (lab.regular hr) hk
    (by simpa only [Fintype.card_fin] using hd) (E.independent hr eq)

end Embedding

variable [Nonempty V]

theorem Tight.degrees (ht : Tight G k d) (hr : Regular G k) (hk : 0 < k) :
    k < d ∧ d ≤ 2*k ∧ d ≤ Fintype.card V ∧ d ∣ Fintype.card V * k := by
  obtain ⟨A,I,F,E,gt,eq⟩ := ht
  have lab : Labels G E.pattern := E.induced
  have reg := lab.regular hr
  have base : E.pattern.TightAt k :=
    ⟨A,I,F,E.layout,gt,by simpa only [Fintype.card_fin] using eq⟩
  have hd := ((Pattern.tight_iff reg hk).mp base).1
  rw [Fintype.card_fin] at hd
  obtain ⟨x,s,y,h⟩ := Pattern.has_arc reg hk
  have hw := E.independent hr eq
  have htop := E.layout.degree_bound hw reg h
  rw [Fintype.card_fin] at htop
  refine ⟨hd,htop,E.size_bound gt hw,Fintype.card V - (Fintype.card A - Fintype.card V),?_⟩
  rw [Nat.mul_sub, Nat.mul_comm d (Fintype.card V),
    Nat.mul_comm d (Fintype.card A - Fintype.card V),eq,Nat.mul_sub,
    Nat.sub_sub_self (Nat.mul_le_mul_left _ hd.le)]

theorem Tight.no_square_degrees (ht : Tight G k d) (hr : Regular G k)
    (hk : 0 < k) (hf : NoSquare G) :
    d = 2*k ∨ (k = 2 ∧ d = 3) ∨ (k = 4 ∧ d = 6) := by
  obtain ⟨hd,htop,_⟩ := ht.degrees hr hk
  rcases htop.lt_or_eq with h | h
  · right
    obtain ⟨A,I,F,E,_,eq⟩ := ht
    have lab : Labels G E.pattern := E.induced
    have b := E.layout.strict_pairs (lab.square_free hf) (E.independent hr eq)
      (lab.regular hr) (by simpa only [Fintype.card_fin] using hd)
      (by simpa only [Fintype.card_fin] using h)
    simpa only [Fintype.card_fin] using b
  · exact Or.inl h

end TightCayley
