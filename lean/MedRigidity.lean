import MedRay
noncomputable section
namespace Med
variable {s : Site} {u v w x y r p q : E} {t : ℝ}

lemma Least.summand (h : Least s u v w) (gx : Good s x) (gy : Good s y)
    (T : 0<t) (e : x+y=t • u) : Ray u x := by
  rcases h.rays gx with h'|⟨a,A,ax⟩|⟨a,A,ax⟩
  · exact h'
  · have eq : y = (t+a) • u + a • w := by
      rw [show y=t • u - x by rw [← e]; module,ax,h.lin]; module
    exact (h.rot.rot.swap.cone gy A (by linarith : a ≤ t+a) eq).elim
  · have eq : y = (t+a) • u + a • v := by
      rw [show y=t • u - x by rw [← e]; module,ax,h.lin]; module
    exact (h.cone gy A (by linarith : a ≤ t+a) eq).elim

lemma Tri.det_or_eq (h : Tri s r p q) (hx : x ∈ ({r,p,q} : Set E))
    (hy : y ∈ ({r,p,q} : Set E)) (d : D x y=0) : x=y := by
  have d' : D y x = 0 := by unfold D at *; linarith
  have a := h.indep
  have b := h.rot.indep
  have c := h.rot.rot.indep
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with he|he|he <;> rw [he] at d d' ⊢ <;>
    first | exact (a d).elim | exact (b d).elim | exact (c d).elim |
      exact (a d').elim | exact (b d').elim | exact (c d').elim

def Fixed (B N : Set E) := ∀ x ∈ N, x ∉ B → ∃ y ∈ N, ∃ z ∈ N, y ≠ z ∧ y+z=x+x

lemma Least.extreme {B N : Set E} (h : Least s u v w) (M : Fixed B N)
    (G : ∀ x ∈ N, Good s x) (T : 0<t) (ht : t • u ∈ N)
    (ex : (∀ i : ℝ, 0<i → i • u ∈ N → t ≤ i) ∨
      (∀ i : ℝ, 0<i → i • u ∈ N → i ≤ t)) : t • u ∈ B := by
  by_contra no
  obtain ⟨a,ha,b,hb,ne,e⟩ := M _ ht no
  rw [← add_smul] at e
  obtain ⟨i,I,ei⟩ := h.summand (G _ ha) (G _ hb) (add_pos T T) e
  obtain ⟨j,J,ej⟩ := h.summand (G _ hb) (G _ ha) (add_pos T T) (by rw [add_comm,e])
  rw [ei,ej,← add_smul] at e
  have eq := smul_left_injective ℝ h.U.2.2 e
  have ab : i=j := by
    rw [ei] at ha
    rw [ej] at hb
    rcases ex with f|f <;> linarith [f i I ha,f j J hb]
  exact ne (by rw [ei,ej,ab])

lemma Least.member {N : Set E} (h : Least s u v w) (b : Tri s r p q)
    (f : N.Finite) (M : Fixed {r,p,q} N) (G : ∀ x ∈ N, Good s x)
    (X : x ∈ N) (R : Ray u x) : x ∈ ({r,p,q} : Set E) := by
  obtain ⟨t,T,rfl⟩ := R
  let I := {a : ℝ | 0 < a ∧ a • u ∈ N}
  have F : I.Finite := (f.preimage (smul_left_injective ℝ h.U.2.2).injOn).subset
    (fun a ha => ha.2)
  have non : I.Nonempty := ⟨t,T,X⟩
  obtain ⟨i,⟨hi,hi'⟩,il⟩ := Set.exists_min_image I id F non
  obtain ⟨j,⟨hj,hj'⟩,jl⟩ := Set.exists_max_image I id F non
  have ai := h.extreme M G hi hi' (.inl (fun k l m => il k ⟨l,m⟩))
  have aj := h.extreme M G hj hj' (.inr (fun k l m => jl k ⟨l,m⟩))
  have ij := smul_left_injective ℝ h.U.2.2 (b.det_or_eq ai aj (by simp [D]; ring))
  have it : i ≤ t := il t ⟨T,X⟩
  have tj : t ≤ j := jl t ⟨T,X⟩
  rwa [show t=i by linarith]

lemma rigidity {N : Set E} (b : Tri s r p q)
    (f : N.Finite) (M : Fixed {r,p,q} N) (G : ∀ x ∈ N, Good s x) :
    N ⊆ ({r,p,q} : Set E) := by
  obtain ⟨a,c,d,h⟩ := b.minimize
  intro x hx
  rcases h.rays (G _ hx) with i|i|i
  · exact h.member b f M G hx i
  · exact h.rot.member b f M G hx i
  · exact h.rot.rot.member b f M G hx i
end Med
