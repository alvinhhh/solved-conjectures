import WindowDetect
import PowerCriterion

namespace PackingCutoff
namespace RowCuts

variable {m r t : ℕ} {π : Perm (m+r)} {u : ℕ → ℕ}

private theorem propagate (hu : RowCuts m r π t u) {i k a b : ℕ}
    (hik : i ≤ k) (hk : k < t+2) (ha : a < m+r)
    (he : i*r+a = k*r+b) :
    rank π a ≤ u i ↔ rank π b ≤ u k := by
  induction k, hik using Nat.le_induction generalizing b with
  | base =>
    have hab := Nat.add_left_cancel he
    rw [hab]
  | succ k hik ih =>
    have hi := Nat.mul_le_mul_right r hik
    rw [Nat.succ_mul k r, Nat.add_assoc] at he
    have hbm : b < m := by omega
    exact (ih (b := r+b) (by omega) he).trans (hu.adjacent k (by omega) b hbm)

/-- Select physical positions in an initial segment of some window.
Consistent row cuts give the same answer in every window containing a position. -/
def selected (m r : ℕ) (π : Perm (m+r)) (t : ℕ) (u : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ i < t+2, ∃ a < m+r, i*r+a = x ∧ rank π a ≤ u i

theorem selected_iff (hu : RowCuts m r π t u) {i a : ℕ} (hi : i < t+2) (ha : a < m+r) :
    selected m r π t u (i*r+a) ↔ rank π a ≤ u i := by
  refine ⟨?_, fun he => ⟨i,hi,a,ha,rfl,he⟩⟩
  rintro ⟨k,hk,b,hb,he,hb'⟩
  rcases le_total i k with h | h
  · exact (hu.propagate h hk ha he.symm).mpr hb'
  · exact (hu.propagate h hi hb he).mp hb'

/-- The two end positions have no unselected predecessors in any window. -/
theorem endpoint_cuts (hu : RowCuts m r π t u) :
    ∃ x < r, ∃ y, m+(t+1)*r ≤ y ∧ y < m+((t+1)+1)*r ∧
      ¬ selected m r π t u x ∧ ¬ selected m r π t u y ∧
      ∀ i < t+2, ∀ a < m+r, i*r+a = x ∨ i*r+a = y → rank π a = u i + 1 := by
  obtain ⟨x,hx,hxe⟩ := hu.first
  obtain ⟨b,hb,hb',hbe⟩ := hu.last
  refine ⟨x,hx,(t+1)*r+b,by omega,by rw [Nat.succ_mul (t+1)]; omega,?_,?_,?_⟩
  · have h := hu.selected_iff (by omega : 0 < t+2) (by omega : x < m+r)
    rw [zero_mul, zero_add, hxe] at h
    exact mt h.mp (by omega)
  · rw [hu.selected_iff (by omega : t+1 < t+2) hb', hbe]
    omega
  · intro i hi a ha he
    rcases he with he | he
    · have hi0 : i = 0 := by
        by_contra hn
        have h := Nat.mul_le_mul_right r (by omega : 1 ≤ i)
        rw [one_mul] at h
        omega
      subst i
      rw [zero_mul, zero_add] at he
      rw [he, hxe]
    · have hi' : i = t+1 := by
        by_contra hn
        have h := Nat.mul_le_mul_right r (by omega : i+1 ≤ t+1)
        rw [Nat.succ_mul i] at h
        omega
      subst i
      rw [Nat.add_left_cancel he, hbe]

end RowCuts
end PackingCutoff

namespace PackingCutoff

variable {n : ℕ}

private def level (s : ℕ → Prop) [DecidablePred s] (x y a : ℕ) : ℕ :=
  if s a then 0 else if a = x then 1 else if a = y then 2 else 3

private def Ordered (s : ℕ → Prop) [DecidablePred s] (x y : ℕ) (w p : Perm n) : Prop :=
  ∀ a < n, ∀ b < n, rank p a < rank p b ↔
    level s x y a < level s x y b ∨
      level s x y a = level s x y b ∧ rank w a < rank w b

private theorem arrange (s : ℕ → Prop) [DecidablePred s] (x y : ℕ) (w : Perm n) :
    ∃ p : Perm n, Ordered s x y w p := by
  let key (a : ℕ) : ℕ ×ₗ ℕ := toLex (level s x y a, rank w a)
  obtain ⟨p,hp⟩ := standardize n key (fun _ ha _ hb he =>
    rank_inj w ha hb (congrArg Prod.snd (toLex.injective he)))
  refine ⟨p, ?_⟩
  intro a ha b hb
  rw [hp a ha b hb]
  exact Prod.Lex.toLex_lt_toLex

private theorem level_cases {s : ℕ → Prop} [DecidablePred s] {x y a : ℕ} (ha : a ≠ y) :
    (level s x y a = 0 ∧ level s y x a = 0) ∨
    (level s x y a = 1 ∧ level s y x a = 2) ∨
    (level s x y a = 3 ∧ level s y x a = 3) := by
  by_cases hs : s a
  · exact Or.inl (by simp [level, hs])
  · by_cases he : a = x
    · exact Or.inr (Or.inl (by
        constructor
        · rw [level, ite_eq_right hs, ite_eq_left he]
        · rw [level, ite_eq_right hs, ite_eq_right ha, ite_eq_left he]))
    · exact Or.inr (Or.inr (by simp [level, hs, he, ha]))

private theorem ordered_same {s : ℕ → Prop} [DecidablePred s] {x y : ℕ} {w p q : Perm n}
    (hp : Ordered s x y w p) (hq : Ordered s y x w q)
    {a b : ℕ} (ha : a < n) (hb : b < n) (hay : a ≠ y) (hby : b ≠ y) :
    rank p a < rank p b ↔ rank q a < rank q b := by
  rw [hp a ha b hb, hq a ha b hb]
  have h₁ := level_cases (s := s) (x := x) hay
  have h₂ := level_cases (s := s) (x := x) hby
  omega

private theorem ordered_respects {s : ℕ → Prop} [DecidablePred s] {x y : ℕ} {w p : Perm n}
    (hp : Ordered s x y w p) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hlt : rank w a < rank w b) (h : s a ∨ (¬s b ∧ b ≠ x ∧ b ≠ y)) :
    rank p a < rank p b := by
  have hle : level s x y a ≤ level s x y b := by
    rcases h with h | ⟨h,hx,hy⟩
    · rw [level, ite_eq_left h]
      exact Nat.zero_le _
    · have htop : level s x y b = 3 := by
        rw [level, ite_eq_right h, ite_eq_right hx, ite_eq_right hy]
      rw [htop, level]
      split
      · omega
      split
      · omega
      split <;> omega
  exact (hp a ha b hb).mpr (hle.lt_or_eq.imp_right fun he => ⟨he,hlt⟩)

private theorem ordered_xy {s : ℕ → Prop} [DecidablePred s] {x y : ℕ} {w p : Perm n}
    (hp : Ordered s x y w p) (hx : x < n) (hy : y < n) (hxy : x ≠ y)
    (hsx : ¬s x) (hsy : ¬s y) : rank p x < rank p y := by
  apply (hp x hx y hy).mpr
  exact Or.inl (by simp [level, hsx, hsy, Ne.symm hxy])

/-- Stable sorting by an initial segment, then x and y in either order,
changes comparisons only on the pair. Both orders preserve every strict
comparison whose lower point is selected or whose upper point is outside
the selected set and the pair. -/
theorem two_orders (s : ℕ → Prop) (w : Perm n) {x y : ℕ} (hx : x < n) (hy : y < n)
    (hxy : x ≠ y) (hsx : ¬s x) (hsy : ¬s y) :
    ∃ p q : Perm n, p ≠ q ∧
      (∀ a < n, ∀ b < n, (a ≠ x ∧ b ≠ x) ∨ (a ≠ y ∧ b ≠ y) →
        (rank p a < rank p b ↔ rank q a < rank q b)) ∧
      (∀ a < n, ∀ b < n, rank w a < rank w b →
        s a ∨ (¬s b ∧ b ≠ x ∧ b ≠ y) →
        rank p a < rank p b ∧ rank q a < rank q b) := by
  classical
  obtain ⟨p,hp⟩ := arrange s x y w
  obtain ⟨q,hq⟩ := arrange s y x w
  refine ⟨p,q,?_,?_,?_⟩
  · intro he
    subst q
    exact lt_asymm (ordered_xy hp hx hy hxy hsx hsy)
      (ordered_xy hq hy hx hxy.symm hsy hsx)
  · intro a ha b hb h
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact (ordered_same hq hp ha hb h₁ h₂).symm
    · exact ordered_same hp hq ha hb h₁ h₂
  · intro a ha b hb hlt h
    exact ⟨ordered_respects hp ha hb hlt h,
      ordered_respects hq ha hb hlt (h.imp_right fun h => ⟨h.1,h.2.2,h.2.1⟩)⟩

end PackingCutoff

namespace PackingCutoff

variable {m r t j : ℕ} {π : Perm (m+r)}

private theorem fits_of_lt {p : Perm (m+j*r)}
    (h : ∀ i < j, ∀ a < m+r, ∀ b < m+r,
      rank π a < rank π b → rank p (i*r+a) < rank p (i*r+b)) :
    Fits m r π j p := by
  intro i hi a ha b hb
  refine ⟨fun hlt => ?_, h i hi a ha b hb⟩
  rcases lt_trichotomy (rank π a) (rank π b) with h' | h' | h'
  · exact h'
  · have := rank_inj π ha hb h'
    subst b
    exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (h i hi b hb a ha h')).elim

/-- A consistent family of initial segments yields two packings by
inserting their exceptional next positions in opposite orders. -/
theorem cuts_collision (ha : Admissible m r π) {u : ℕ → ℕ}
    (hu : RowCuts m r π t u) (hj : 2 ≤ t+1) :
    ¬Function.Injective (split m r π (t+1) hj) := by
  obtain ⟨x,hx,y,hy,hy',hsx,hsy,hend⟩ := hu.endpoint_cuts
  have hstep := Nat.mul_le_mul_right r (show 1 ≤ t by omega)
  rw [one_mul] at hstep
  have hlen : m+((t+1)+1)*r = m+(t+1)*r+r := by rw [Nat.succ_mul (t+1) r, Nat.add_assoc]
  have hlen' : m+(t+1)*r ≤ m+(t+2)*r :=
    Nat.add_le_add_left (Nat.mul_le_mul_right r (show t+1 ≤ t+2 by omega)) m
  have hlast : (t+1)*r = t*r+r := Nat.succ_mul t r
  have hx' : x < m+((t+1)+1)*r := by omega
  have hpos : 0 < N m r π (t+2) :=
    (Nat.pow_pos (N_two_pos ha)).trans_le (power_bound m r π (t+2) (by omega))
  obtain ⟨w⟩ := (Nat.card_pos_iff.mp hpos).1
  obtain ⟨p,q,hne,hmatch,hkeep⟩ :=
    two_orders (RowCuts.selected m r π t u) w.val hx' hy' (by omega : x ≠ y) hsx hsy
  have h (i : ℕ) (hi : i < t+2) (a : ℕ) (ha' : a < m+r) (b : ℕ) (hb : b < m+r)
      (hlt : rank π a < rank π b) :
      rank p (i*r+a) < rank p (i*r+b) ∧ rank q (i*r+a) < rank q (i*r+b) := by
    have hbound := Nat.mul_le_mul_right r (show i+1 ≤ t+2 from hi)
    rw [Nat.succ_mul i] at hbound
    apply hkeep (i*r+a) (by omega) (i*r+b) (by omega) ((w.property i hi a ha' b hb).mpr hlt)
    rw [hu.selected_iff hi ha', hu.selected_iff hi hb]
    by_cases hle : rank π a ≤ u i
    · exact Or.inl hle
    · have hne' : ¬ (i*r+b = x ∨ i*r+b = y) :=
        fun he => by have := hend i hi b hb he; omega
      exact Or.inr ⟨by omega, fun he => hne' (Or.inl he), fun he => hne' (Or.inr he)⟩
  have hp : Fits m r π (t+2) p := fits_of_lt fun i hi a ha' b hb hlt =>
    (h i hi a ha' b hb hlt).1
  have hq : Fits m r π (t+2) q := fits_of_lt fun i hi a ha' b hb hlt =>
    (h i hi a ha' b hb hlt).2
  intro hinj
  apply hne
  suffices he : (⟨p,hp⟩ : Packs m r π (t+2)) = ⟨q,hq⟩ from congrArg Subtype.val he
  apply hinj
  apply (split_congr_iff hj _ _).mpr
  constructor
  · intro a _ ha' b _ hb
    exact hmatch a (by omega) b (by omega) (Or.inr ⟨by omega, by omega⟩)
  · intro a ha' ha'' b hb hb'
    rw [Nat.add_sub_cancel] at ha' hb
    exact hmatch a ha'' b hb' (Or.inl ⟨by omega, by omega⟩)

theorem Represents.expose {F : Frame m r} (hp : Represents F π) (ha : Admissible m r π)
    (t : ℕ) (_ : 0 < t) (hw : F.Walk t) (hj : 2 ≤ t+1) :
    ¬ Function.Injective (split m r π (t+1) hj) := by
  obtain ⟨u,hu⟩ := hp.cuts_of_walk hw
  exact cuts_collision ha hu hj

end PackingCutoff

#print axioms PackingCutoff.RowCuts.selected_iff
#print axioms PackingCutoff.RowCuts.endpoint_cuts
#print axioms PackingCutoff.two_orders
#print axioms PackingCutoff.cuts_collision
#print axioms PackingCutoff.Represents.expose
