import SharpLoss
import SharpUnique

/-! At the first deviation from the sharp series either a period was not
used in full, or the injection killed an extra subgroup. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G] {m : ℕ}
variable {H : AddSubgroup G} {A : Set G} {t w : Tail G} {s r : Series G}

theorem Driven.gap (spacing : Spacing G m) (ha : A.Nonempty)
    (d : Driven A H t) (v : Valid A H w) :
    w = t ∨ m * weight A w ≤ count H A := by
  induction w generalizing H t with
  | nil =>
    left
    rw [Valid] at v
    exact Driven.unique (show Driven A H [] from v) d
  | cons a w ih =>
    obtain ⟨U,V⟩ := a
    rw [Valid] at v
    obtain ⟨hu,uv,inj,p,vw⟩ := v
    cases t with
    | nil =>
      rw [Driven] at d
      exact (hu.not_ge (d.symm ▸ le_top)).elim
    | cons b t =>
      obtain ⟨K,L⟩ := b
      rw [Driven] at d
      obtain ⟨hk,kl,ck,pl,dt⟩ := d
      have hku : K ≤ U := by
        obtain ⟨D,hD⟩ := vw.nonempty ha
        have reach := reach_injection hu.le inj
        rw [ck,← no_common_period uv p hD]
        exact reach.mono
      have hc : count H A = count K A := by
        rw [ck]
        exact (count_eq (le_common _ _) (thin_of_common_lt
          (ck ▸ (lt_of_lt_of_le kl (show L ≤ ⊤ from le_top))))).mpr le_rfl
      rcases hku.eq_or_lt with e|lt
      · subst U
        have diff : V = L ∧ w = t ∨ m * weight A w ≤ count V A := by
          have vl : V ≤ L := p.trans pl.ge
          rcases vl.eq_or_lt with e|lt
          · subst V
            exact (ih dt vw).imp_left fun he => ⟨rfl,he⟩
          exact Or.inr (partial_loss spacing lt (by rw [phase_eq uv.le p,pl]) ha vw)
        rcases diff with ⟨rfl,rfl⟩|loss
        · exact Or.inl rfl
        right
        rw [weight,hc,period_count uv.le p,Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ loss
      · right
        have thin : Thin K U A := fun a ha' b hb e => hk.le (inj a ha' b hb e)
        have valid : Valid A K ((U,V)::w) := ⟨lt,uv,thin,p,vw⟩
        rw [hc]
        exact partial_loss spacing kl pl.le ha valid

theorem series_gap (spacing : Spacing G m) (ha : A.Nonempty)
    (h : Allowed A s) (he : bound A s = count ⊥ A) (v : Allowed A r) (ne : r ≠ s) :
    m * bound A r ≤ count ⊥ A := by
  have g := h.force ha he
  have loss : m * weight A r.2 ≤ count r.1 A := by
    rcases v.1.eq_or_lt with e|lt
    · have e' := e.trans g.1.symm
      have d : Driven A r.1 s.2 := by rw [e']; exact g.2
      exact (d.gap spacing ha v.2).resolve_left (fun et => ne (Prod.ext e' et))
    · apply partial_loss spacing lt _ ha v.2
      rw [phase_eq bot_le v.1]
  rw [bound,period_count bot_le v.1,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ loss

theorem half_bound (ha : A.Nonempty)
    (h : Allowed A s) (he : bound A s = count ⊥ A) (v : Allowed A r) (ne : r ≠ s) :
    2 * bound A r ≤ count ⊥ A :=
  series_gap (spacing_two G) ha h he v ne


end SharpSeries
