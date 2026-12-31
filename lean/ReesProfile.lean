import ReesFiber

/-!
# The component array for a naturally normal subsemigroup

We store inverse images of subsets of the quotient group. The diagonal
and product conditions imply that these are unions of cosets. Every
entry can be recovered from any cell realizing its ordered pair of
components, once a normalized chart is fixed.
-/

namespace ReesNormal

variable {I G J C : Type} [Group G]

def live (c : I → C) (d : J → C) (T : Space I G J → Prop) (x y : C) (a : G) : Prop :=
  ∃ (i : I) (l : J), c i = x ∧ d l = y ∧ T (some (i,a,l))

def realize (c : I → C) (d : J → C) (Z : Prop) (L : C → C → G → Prop) :
    Space I G J → Prop
  | none => Z
  | some (i,a,l) => L (c i) (d l) a

structure ArrayData (p : J → I → Option G) (Z : Prop) (H : Subgroup G)
    (L : C → C → G → Prop) : Prop where
  normal : H.Normal
  entries : ∀ {l i u}, p l i = some u → u ∈ H
  diagonal : ∀ {x a}, L x x a ↔ a ∈ H
  compose : ∀ {x y z a b}, L x y a → L y z b → L x z (a*b)
  zero : ∀ {l i}, p l i = none → Z

variable {p : J → I → Option G} {T : Space I G J → Prop}
  {i j : I} {l m : J} {a b u : G} {c : I → C} {d : J → C} {H : Subgroup G}
  {Z : Prop} {L : C → C → G → Prop} {x y z : C}

theorem Chart.read (r : Chart p c d) (t : NNormal p T) (s : Matches p T H)
    (i : I) (l : J) (a : G) : live c d T (c i) (d l) a ↔ T (some (i,a,l)) := by
  constructor
  · rintro ⟨j,m,h,k,g⟩
    exact r.transport t s h.symm k.symm g
  exact fun h => ⟨i,l,rfl,rfl,h⟩

theorem Chart.pair (r : Chart p c d) (x : C) : ∃ i l, c i = x ∧ p l i = some 1 := by
  obtain ⟨i,hi⟩ := r.all x
  obtain ⟨l,hl⟩ := r.col i
  exact ⟨i,l,hi,hl⟩

theorem Chart.extract (r : Chart p c d) (t : NNormal p T) (s : Matches p T H)
    (n : H.Normal) : ArrayData p (T none) H (live c d T) := by
  refine ⟨n,fun e => r.contains t s e,?_,?_,?_⟩
  · intro x a
    obtain ⟨i,l,rfl,h⟩ := r.pair x
    have w := (r.read t s i l a).trans (r.diagonal t s (r.edge h))
    rw [← r.edge h] at w
    exact w
  · rintro x y z a b ⟨i,l,rfl,rfl,ha⟩ ⟨j,m,h,rfl,hb⟩
    obtain ⟨k,e⟩ := r.row l
    have f := r.transport t s ((r.edge e).trans h.symm) rfl hb
    exact ⟨i,m,rfl,rfl,by simpa [mul,e] using t.prod ha f⟩
  intro l i e
  obtain ⟨k,f⟩ := r.row l
  obtain ⟨m,h⟩ := r.col i
  have g := t.prod ((r.walk (r.edge f)).fill t s H.one_mem)
    ((r.walk (r.edge h)).fill t s H.one_mem)
  simpa [mul,e] using g

theorem ArrayData.coset (v : ArrayData p Z H L) (e : a⁻¹*b ∈ H) :
    L x y a ↔ L x y b := by
  constructor
  · intro h
    simpa using v.compose h (v.diagonal.mpr e)
  intro h
  have g : b⁻¹*a ∈ H := by simpa using H.inv_mem e
  simpa using v.compose h (v.diagonal.mpr g)

theorem ArrayData.on_edge (v : ArrayData p Z H L) (r : Chart p c d)
    (e : p l i = some u) : realize c d Z L (some (i,a,l)) ↔ u*a ∈ H := by
  change L (c i) (d l) a ↔ _
  rw [r.edge e,v.diagonal,H.mul_mem_cancel_left (v.entries e)]

theorem ArrayData.prod (v : ArrayData p Z H L) (r : Chart p c d)
    {f g} (hf : realize c d Z L f) (hg : realize c d Z L g) :
    realize c d Z L (mul p f g) := by
  rcases f with _|⟨i,a,l⟩
  · exact hf
  rcases g with _|⟨j,b,m⟩
  · exact hg
  cases e : p l j with
  | none => simpa [mul,e,realize] using v.zero e
  | some u =>
    change L (c j) (d m) b at hg
    rw [r.edge e] at hg
    have z : L (c i) (d m) (a*u*b) :=
      v.compose (v.compose (show L (c i) (d l) a from hf)
        (v.diagonal.mpr (v.entries e))) hg
    simpa [mul,e,realize] using z

theorem ArrayData.step (v : ArrayData p Z H L) (r : Chart p c d)
    {f g} (hf : realize c d Z L f) (e : Natural p f g) : realize c d Z L g := by
  rcases natural_transfer.mp e with rfl|⟨i,j,l,m,a,b,s,t,w,rfl,rfl,li,mj,eq⟩
  · exact hf
  have q := (v.on_edge r li).mp hf
  have h := v.normal.conj_mem' (a*s) (v.normal.mem_comm q) w
  apply (v.on_edge r mj).mpr
  simpa only [mul_assoc,inv_mul_cancel_left] using
    (show w⁻¹ * (w*t*b) ∈ H by rw [← eq,← mul_assoc]; exact h)

theorem ArrayData.realized (v : ArrayData p Z H L) (r : Chart p c d) :
    NNormal p (realize c d Z L) ∧ Hits p (realize c d Z L) := by
  obtain ⟨i,l,e⟩ := r.base
  have z : realize c d Z L (some (i,1,l)) := (v.on_edge r e).mpr (by simp)
  exact ⟨⟨⟨_,z⟩,v.prod r,v.step r⟩,i,l,1,1,e,z⟩

theorem Chart.recover (r : Chart p c d) (Z : Prop) (L : C → C → G → Prop) :
    live c d (realize c d Z L) = L := by
  funext x y a
  apply propext
  constructor
  · rintro ⟨i,l,rfl,rfl,h⟩
    exact h
  intro h
  obtain ⟨i,rfl⟩ := r.all x
  obtain ⟨j,l,rfl,e⟩ := r.pair y
  exact ⟨i,l,rfl,(r.edge e).symm,by simpa [realize,r.edge e] using h⟩

theorem supported_iff (r : Chart p c d) (fin : ∀ a : G, ∃ n : ℕ, a^(n+1) = 1) :
    NNormal p T ∧ Hits p T ↔ ∃ (Z : Prop) (H : Subgroup G) (L : C → C → G → Prop),
      ArrayData p Z H L ∧ T = realize c d Z L := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,l,li⟩ := r.base
    obtain ⟨H,n,s⟩ := t.subgroup li h fin
    refine ⟨T none,H,live c d T,r.extract t s n,?_⟩
    funext x
    rcases x with _|⟨j,a,m⟩
    · rfl
    exact propext (r.read t s j m a).symm
  rintro ⟨Z,H,L,v,rfl⟩
  exact v.realized r

end ReesNormal
