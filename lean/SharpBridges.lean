import SharpForced

/-! Full period groups grow with the kernel. Every code at a stage of
a competing series is the projection of a code at the corresponding stage
of an exact series. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G]
variable {H K L U V : AddSubgroup G} {A B : Set G}

theorem spread_twice (hk : H ≤ K) (B : Set G) :
    spread K (spread H B) = spread K B := by
  apply Set.Subset.antisymm
  · rintro x ⟨y,⟨z,hz,e⟩,f⟩
    exact ⟨z,hz,by simpa only [sub_add_sub_cancel] using K.add_mem f (hk e)⟩
  · rintro x ⟨y,hy,he⟩
    exact ⟨y,self_spread H B hy,he⟩

theorem per_spread (K : AddSubgroup G) (B : Set G) : per B ≤ per (spread K B) := by
  apply le_per_iff.mpr
  rintro x ⟨y,hy,he⟩ u hu
  exact ⟨y+u,per_add hu hy,by rwa [show x + u - (y + u) = x - y by abel]⟩

theorem phase_mono (A : Set G) (hk : H ≤ K) : phase H A ≤ phase K A := by
  have e := per_spread K (spread H A)
  rw [spread_twice hk] at e
  exact e

structure Reach (A : Set G) (H V : AddSubgroup G) : Prop where
  le : H ≤ V
  lifts : ∀ D, Cover V A D → ∃ B, Cover H A B ∧ spread V B = D

theorem Reach.refl (A : Set G) (H : AddSubgroup G) : Reach A H H := by
  refine ⟨le_rfl,fun D h => ⟨D,h,?_⟩⟩
  exact Set.Subset.antisymm (spread_le h.stable) (self_spread _ _)

theorem Reach.trans (h : Reach A H K) (g : Reach A K L) : Reach A H L := by
  refine ⟨h.le.trans g.le,?_⟩
  intro D hD
  obtain ⟨C,hC,rfl⟩ := g.lifts D hD
  obtain ⟨B,hB,rfl⟩ := h.lifts C hC
  exact ⟨B,hB,(spread_twice g.le _).symm⟩

theorem reach_injection (hk : H ≤ K) (inj : Thin H K A) : Reach A H K := by
  refine ⟨hk,fun D h => ⟨D,h.restrict hk inj,?_⟩⟩
  exact Set.Subset.antisymm (spread_le h.stable) (self_spread _ _)

theorem reach_period (kl : K ≤ L) (p : L ≤ phase K A) : Reach A K L := by
  refine ⟨kl,?_⟩
  intro D hD
  let f : Paint K L D := fun _ => 0
  have s := selected_choice f hD kl
  exact ⟨_,s.lift hD kl p,s.image⟩

theorem Reach.mono (h : Reach A H K) : common H A ≤ common K A := by
  intro x hx D hD
  obtain ⟨B,hB,rfl⟩ := h.lifts D hD
  exact per_spread _ _ (hx B hB)

theorem Reach.project (r : Reach A H V) (hk : H ≤ K)
    (hk' : K ≤ common H A) (kl : K ≤ L) (p : L ≤ phase K A) (lv : L ≤ V) :
    Reach A L V := by
  refine ⟨lv,?_⟩
  intro D hD
  obtain ⟨B,hB,rfl⟩ := r.lifts D hD
  have h := hB.enlarge hk (fun _ hx => hk' hx B hB)
  exact ⟨_,h.project kl p,spread_twice lv B⟩


end SharpSeries
