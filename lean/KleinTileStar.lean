import KleinTileEdges

/-! A large clique of edges is a star. -/

namespace KleinTile

variable {V I : Type} [AddCommGroup V] [DecidableEq V] [Fintype I]
    {P : Geometry V I} {D : Finset V} {a b c : V} (K : Circuit P)

theorem Circuit.small_triangle (ha : a ∈ K.C) (hb : b ∈ K.C) (hc : c ∈ K.C)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cl : Clique P D) (z : 0 ∈ D)
    (e : a+b ∈ D) (f : a+c ∈ D) (g : b+c ∈ D) : D.card ≤ 4 := by
  have inc : D ⊆ ({0,a+b,a+c,b+c} : Finset V) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases K.star_edge ha hb ab cl z e hx with u|u
    · rcases K.two_options ha hb hc ab ac bc cl g hx u with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases K.two_options hb ha hc (Ne.symm ab) bc ac cl f hx u with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.trans (add_comm _ _)))
      · exact Or.inr (Or.inr (Or.inr h))
  apply (Finset.card_le_card inc).trans
  have e1 := Finset.card_insert_le (0 : V) ({a+b,a+c,b+c} : Finset V)
  have e2 := Finset.card_insert_le (a+b) ({a+c,b+c} : Finset V)
  have e3 := Finset.card_insert_le (a+c) ({b+c} : Finset V)
  rw [Finset.card_singleton] at e3
  omega

theorem Circuit.large_star (sz : D.card = 8) (cl : Clique P D) (z : 0 ∈ D) :
    ∃ a, D = K.star a := by
  have nz : ∃ x ∈ D, x ≠ 0 := by
    by_contra! h
    have sub : D ⊆ ({0} : Finset V) := fun x hx => Finset.mem_singleton.mpr (h x hx)
    have b := Finset.card_le_card sub
    rw [Finset.card_singleton] at b
    omega
  obtain ⟨x,hx,n⟩ := nz
  have miss := cl 0 z x hx
  rw [zero_add] at miss
  obtain ⟨a,ha,b,hb,ab,rfl⟩ := K.edge x n miss
  have le (u : V) : (K.star u).card ≤ D.card :=
    Finset.card_image_le.trans (by rw [sz,K.eight])
  by_cases s : D ⊆ K.star a
  · exact ⟨a,Finset.eq_of_subset_of_card_le s (le a)⟩
  by_cases t : D ⊆ K.star b
  · exact ⟨b,Finset.eq_of_subset_of_card_le t (le b)⟩
  obtain ⟨c,hc,ac,bc,f⟩ := K.witness ha hb ab cl z hx t
  obtain ⟨d,hd,bd,ad,g⟩ := K.witness hb ha (Ne.symm ab) cl z (by rw [add_comm]; exact hx) s
  have cd : c = d := by
    rcases K.meet _ ha _ hc _ hb _ hd ac bd (cl _ f _ g) with h|h|h|h
    · exact (ab h).elim
    · exact (ad h).elim
    · exact (bc h.symm).elim
    · exact h
  rw [← cd] at g
  have e := K.small_triangle ha hb hc ab ac bc cl z hx f g
  omega

theorem Circuit.classify (sz : D.card = 8) (cl : Clique P D) :
    ∃ a, D = K.star a := by
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  let E := D.image (fun z => r+z)
  have z : 0 ∈ E := Finset.mem_image.mpr ⟨r,hr,P.double _⟩
  have c : Clique P E := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [add_add_add_comm,P.double,zero_add]
    exact cl _ ha _ hb
  have e : E.card = 8 := (Finset.card_image_of_injective _
      (show Function.Injective (fun x : V => r+x) from fun _ _ h => add_left_cancel h)).trans sz
  obtain ⟨a,eq⟩ := K.large_star e c z
  refine ⟨r+a,Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_le.trans (by rw [sz,K.eight]))⟩
  intro x hx
  have mem : r+x ∈ E := Finset.mem_image_of_mem _ hx
  rw [eq] at mem
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp mem
  exact Finset.mem_image.mpr ⟨u,hu,by rw [add_assoc,he,← add_assoc,P.double,zero_add]⟩


end KleinTile
