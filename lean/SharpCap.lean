import SharpJoint

/-! A fixed point with all tile-period steps restricted to the span
of the given codes extends to an unrestricted common fixed point. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {A B : Set G} {C : Set (Set G)}
variable {H K V S : AddSubgroup G} {x y : G}

theorem slice_iff (bs : B ⊆ S) :
    x ∈ spread (V ⊓ S) B ↔ x ∈ spread V B ∧ x ∈ S := by
  constructor
  · rintro ⟨b,hb,e⟩
    refine ⟨⟨b,hb,e.1⟩,?_⟩
    simpa only [sub_add_cancel] using S.add_mem e.2 (bs hb)
  · rintro ⟨⟨b,hb,e⟩,xs⟩
    exact ⟨b,hb,e,S.sub_mem xs (bs hb)⟩

theorem slice_period (bs : B ⊆ S) (ys : y ∈ S) (yp : y ∈ phase V B) :
    y ∈ phase (V ⊓ S) B := by
  intro x
  rw [slice_iff bs,slice_iff bs,yp x]
  exact and_congr_right fun _ =>
    ⟨fun h => by simpa only [add_sub_cancel_right] using S.sub_mem h ys,
     fun h => S.add_mem h ys⟩

theorem Supplied.joint_extend (h : Supplied A C)
    (fix : joint (V ⊓ hull C) C ≤ V ⊓ hull C) : joint V C ≤ V := by
  intro x hx
  obtain ⟨B,hB⟩ := h.1
  have c : Cover ⊥ A B := h.2 hB
  have hx' := per_add (joint_le hB hx) (self_spread V B c.zero)
  rw [zero_add] at hx'
  obtain ⟨b,hb,e⟩ := hx'
  have y : b ∈ joint V C := by
    simpa only [sub_sub_cancel] using (joint V C).sub_mem hx (le_joint V C e)
  have f : b ∈ joint (V ⊓ hull C) C :=
    fun D hd => slice_period (mem_hull hd) (mem_hull hB hb) (joint_le hd y)
  simpa only [sub_add_cancel] using V.add_mem e (fix f).1

theorem FreePath.capped (f : FreePath A C) (h : Supplied A C)
    (p : phase H A ⊓ hull C = H) (q : joint H C ≤ H) : hull C ≤ H := by
  have u : joint (phase H A ⊓ hull C) C ≤ phase H A ⊓ hull C := by rwa [p]
  have v := h.joint_extend u
  have e := f (phase H A) (phase_eq (le_phase H A) le_rfl).le v
  rw [e,top_inf_eq] at p
  exact p.le

theorem FreePath.next_joint (f : FreePath A C) (h : Supplied A C)
    (hs : H < hull C) (p : phase H A ⊓ hull C = H) : H < joint H C :=
  lt_of_le_of_ne (le_joint H C) fun eq => hs.not_ge (f.capped h p eq.ge)

theorem FreePath.next_tile (f : FreePath A C) (h : Supplied A C)
    (hs : joint H C < hull C) : joint H C < phase (joint H C) A ⊓ hull C := by
  apply lt_of_le_of_ne (le_inf (le_phase _ _) hs.le)
  intro e
  exact hs.not_ge (f.capped h e.symm (joint_eq (le_joint H C) le_rfl).le)

theorem Together.cap_lt (h : Together A C H) (hs : H < hull C) :
    phase H A ⊓ hull C < hull C := by
  apply lt_of_le_of_ne inf_le_right
  intro e
  exact hs.not_ge (h.bound (e.ge.trans inf_le_left))

theorem cap_closed (A : Set G) (hs : H ≤ S) :
    phase (phase H A ⊓ S) A ⊓ S = phase H A ⊓ S := by
  rw [phase_eq (le_inf (le_phase H A) hs) inf_le_left]


end SharpSeries
