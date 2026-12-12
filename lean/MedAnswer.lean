import MedRigidity
import MedSource
noncomputable section
namespace Med
variable {B L : Set E} {x y z u v w : E}

lemma reflected (hz : Z z) (h : EvenPt (x+z)) : EvenPt (-x+z) := by
  obtain ⟨a,b,rfl⟩ := hz
  obtain ⟨i,j,e⟩ := h
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  simp at h1 h2
  exact ⟨a-i,b-j,Prod.ext (by simp; linarith) (by simp; linarith)⟩

def missing (hz : z ∈ pts B) (bad : z ∉ Mid (pts B)) : Site where
  P := {x | x+z ∈ convexHull ℝ B}
  C := {x | EvenPt (x+z)}
  cv := by
    intro x hx y hy a b ha hb h
    have e : (a • x+b • y)+z = a • (x+z)+b • (y+z) := by
      calc
        _ = (a • x+b • y)+(a+b) • z := by rw [h,one_smul]
        _ = _ := by module
    change a • x + b • y + z ∈ convexHull ℝ B
    rw [e]
    exact convex_convexHull ℝ B hx hy ha hb h
  hz := show (0:E)+z ∈ convexHull ℝ B by simpa using hz.2
  lat := by
    intro x h
    obtain ⟨a,b,e⟩ := (EvenPt.int h)
    obtain ⟨i,j,f⟩ := hz.1
    rw [f] at e
    refine ⟨a-i,b-j,?_⟩
    rw [eq_sub_of_add_eq e]
    apply Prod.ext <;> simp
  neg := reflected hz.1
  tri := by
    intro x y t hx hy ht
    change EvenPt (x+y+t+z)
    obtain ⟨a,b,e⟩ := hz.1
    obtain ⟨i,j,ex⟩ := hx
    obtain ⟨k,l,ey⟩ := hy
    obtain ⟨m,n,et⟩ := ht
    have eq : x+y+t+z = (x+z)+(y+z)+(t+z)-(z+z) := by module
    rw [eq,ex,ey,et,e]
    refine ⟨i+k+m-a,j+l+n-b,Prod.ext ?_ ?_⟩ <;> simp <;> ring
  sub := by
    intro z0 x y m hx hy
    change EvenPt (x - (m:ℝ) • y + z)
    obtain ⟨a,b,e⟩ := z0
    rw [zero_add] at e
    obtain ⟨i,j,ex⟩ := hx
    obtain ⟨k,l,ey⟩ := hy
    have eq : x - (m:ℝ) • y + z = (x+z) - (m:ℝ) • ((y+z)-z) := by module
    rw [eq,ex,ey,e]
    refine ⟨i-m*(k-a),j-m*(l-b),Prod.ext ?_ ?_⟩ <;> simp <;> ring
  no := by
    intro x cx hx nx
    have c' := reflected hz.1 cx
    by_contra ne
    apply bad
    refine ⟨x+z,⟨EvenPt.int cx,hx⟩,-x+z,⟨c'.int,nx⟩,cx,c',?_,by module⟩
    intro he
    exact ne (neg_eq_self.mp (add_right_cancel he).symm)

lemma forced (ev : ∀ q ∈ ({u,v,w} : Set E), EvenPt q)
    (hz : z ∈ pts {u,v,w}) (out : z ∉ ({u,v,w} : Set E))
    (bad : z ∉ Mid (pts {u,v,w})) (m : Mediated {u,v,w} L) (hx : x ∈ L)
    (ex : EvenPt x) : x ∈ ({u,v,w} : Set E) := by
  let s := missing hz bad
  let N : Set E := {p | p+z ∈ L ∧ EvenPt (p+z)}
  have iffB : ∀ p : E, p ∈ ({u-z,v-z,w-z} : Set E) ↔ p+z ∈ ({u,v,w} : Set E) := by
    intro p
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,eq_sub_iff_add_eq]
  have absent : z ∉ L := by
    intro h
    obtain ⟨a,ha,b,hb,H⟩ := (m.2.2 h).resolve_left out
    exact bad ⟨a,m.2.1 ha,b,m.2.1 hb,H⟩
  have G : ∀ p ∈ N, Good s p := by
    rintro p ⟨hp,ep⟩
    exact ⟨ep,(m.2.1 hp).2,fun e => absent (by simpa [e] using hp)⟩
  have T : ∀ p ∈ ({u,v,w} : Set E), Good s (p-z) := by
    intro p hp
    exact G _ (show p-z+z ∈ L ∧ EvenPt (p-z+z) by rw [sub_add_cancel]; exact ⟨m.1 hp,ev p hp⟩)
  have b : Tri s (u-z) (v-z) (w-z) :=
    ⟨T u (by simp),T v (by simp),T w (by simp),balance hz.2⟩
  have F : L.Finite := (finite_pts (by simp : ({u,v,w} : Set E).Finite)
      (Set.insert_nonempty _ _)).subset m.2.1
  have fn : N.Finite := (F.preimage (show Function.Injective (fun x : E => x+z)
    from fun _ _ h => add_right_cancel h).injOn).subset (fun _ h => h.1)
  have M : Fixed {u-z,v-z,w-z} N := by
    rintro p ⟨hp,_⟩ n
    obtain ⟨a,ha,b',hb,ea,eb,ne,e⟩ := (m.2.2 hp).resolve_left (mt (iffB p).mpr n)
    have na : a-z ∈ N := by change a-z+z ∈ L ∧ EvenPt (a-z+z); simpa using And.intro ha ea
    have nb : b'-z ∈ N := by change b'-z+z ∈ L ∧ EvenPt (b'-z+z); simpa using And.intro hb eb
    refine ⟨a-z,na,b'-z,nb,fun k => ne (sub_left_inj.mp k),?_⟩
    calc
      _ = (a+b')-(z+z) := by module
      _ = _ := by rw [e]; module
  have nx : x-z ∈ N := by change x-z+z ∈ L ∧ EvenPt (x-z+z); simpa using And.intro hx ex
  simpa using (iffB _).mp (rigidity b fn M G nx)

/-- Reznick's planar dichotomy, HRdWY Conjecture 2.12. Repeated points are allowed. -/
theorem planar (u v w : E) (hu : EvenPt u) (hv : EvenPt v) (hw : EvenPt w) :
    MMS {u,v,w} = ({u,v,w} : Set E) ∪ Mid {u,v,w} ∨
    MMS {u,v,w} = pts {u,v,w} := by
  let B : Set E := {u,v,w}
  have ev : ∀ p ∈ B, EvenPt p := by
    simp only [B,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro p (rfl|rfl|rfl) <;> assumption
  by_cases all : pts B ⊆ B ∪ Mid (pts B)
  · right
    exact Set.Subset.antisymm (fun x ⟨_,m,h⟩ => m.2.1 h)
      (fun x h => ⟨pts B,⟨basic ev,Set.Subset.rfl,all⟩,h⟩)
  left
  obtain ⟨z,hz,h⟩ := Set.not_subset.mp all
  have out : z ∉ B := fun i => h (.inl i)
  have bad : z ∉ Mid (pts B) := fun i => h (.inr i)
  refine Set.Subset.antisymm ?_ (low ev)
  rintro p ⟨L,m,hp⟩
  rcases m.2.2 hp with i|⟨a,ha,b,hb,ea,eb,ne,e⟩
  · exact .inl i
  · exact .inr ⟨a,forced ev hz out bad m ha ea,b,forced ev hz out bad m hb eb,ea,eb,ne,e⟩
#print axioms planar
end Med
