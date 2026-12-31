import SharpLoss
import SharpKeep

/-! Moving to a larger period group can eliminate an intervening period
step, in which case the two adjacent injections are composed. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G]
variable {E H K L T V : AddSubgroup G} {A B : Set G} {u : Tail G}

def Spans (A : Set G) : Prop :=
  (0 : G) ∈ A ∧ ∀ H : AddSubgroup G, A ⊆ H → H = ⊤

theorem Spans.nonempty (z : Spans A) : A.Nonempty := ⟨0,z.1⟩

theorem Thin.comp (ih : Thin H K A) (ik : Thin K L A) : Thin H L A :=
  fun a ha b hb e => ih a ha b hb (ik a ha b hb e)

theorem Thin.no_top (z : Spans A) (hk : H < K) (i : Thin H K A) : K ≠ ⊤ := by
  rintro rfl
  apply hk.ne
  apply z.2
  intro a ha
  have h := i a ha 0 z.1 (by simp)
  rwa [sub_zero] at h

theorem Thin.rebase (h : Thin H K A) (hl : H ≤ L) : Thin L K A :=
  fun a ha b hb e => hl (h a ha b hb e)

theorem square_strict (lk : L < K) (e : K ⊓ T = L) : T < K ⊔ T := by
  refine lt_of_le_of_ne le_sup_right ?_
  intro h
  have kt : K ≤ T := by rw [h]; exact le_sup_left
  exact lk.ne (e.symm.trans (inf_eq_left.mpr kt))

theorem factor_diag (K : AddSubgroup G) (A : Set G) : factor K K A = 1 := by
  rw [factor_index,AddSubgroup.relIndex_self,one_pow]

theorem factor_split [Finite G] (hk : H ≤ K) (kl : K ≤ L) (p : L ≤ phase H A)
    (h : Cover L A B) : factor H L A = factor H K A * factor K L A := by
  have q : L ≤ phase K A := p.trans (phase_mono A hk)
  apply Nat.mul_right_cancel (count_pos_iff.mpr ⟨B,h⟩ : 0 < count L A)
  rw [← period_count (hk.trans kl) p,Nat.mul_assoc,← period_count kl q,
    ← period_count hk (kl.trans p)]

theorem merge_step (z : Spans A) (tk : T < K) (kv : K ≤ V)
    (inj : Thin T K A) (p : V ≤ phase K A) (v : Valid A V u) :
    ∃ w, Valid A T w ∧ weight A w = factor K V A * weight A u ∧
      ∀ B, spread T B = spread K B → Keeps B V u → Keeps B T w := by
  rcases kv.eq_or_lt with e|lt
  · subst V
    rw [factor_diag,one_mul]
    cases u with
    | nil =>
      rw [Valid] at v
      exact (inj.no_top z tk v).elim
    | cons a u =>
      obtain ⟨X,Y⟩ := a
      rw [Valid] at v
      obtain ⟨kx,xy,i,q,g⟩ := v
      refine ⟨(X,Y)::u,by rw [Valid]; exact ⟨tk.trans kx,xy,inj.comp i,q,g⟩,rfl,?_⟩
      intro B eq h
      rw [Keeps] at h ⊢
      exact ⟨eq.trans h.1,h.2⟩
  · exact ⟨(K,V)::u,by rw [Valid]; exact ⟨tk,lt,inj,p,v⟩,rfl,fun _ e h => ⟨e,h⟩⟩


end SharpSeries
