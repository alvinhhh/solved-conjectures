import BackupCount
import BackupDouble

/-! Indefinite evasion using points, lines, and intermediate branch vertices. -/
namespace Backup
open Finset

variable {V I : Type} [DecidableEq I] {G : SimpleGraph V} {k : ℕ}

/-- The intermediate states remember either a line to leave or the far end
of a branch. Every state occurs just before the cops move. -/
def Safe (H : Shelter G k) (S : Finset I) (p : I → V) (v : V) : Prop :=
  S.card < 2*k ∧ (∀ j ∈ S, ¬ Near G (p j) v) ∧
    (v ∈ H.points ∨ (∃ a ∈ H.points, ∃ i, v = H.line a i) ∨
      ∃ w ∈ H.points, Near G v w ∧ ∀ j ∈ S, ¬ Threat G (p j) w)

theorem Shelter.escape (H : Shelter G k) (S : Finset I) (p q : I → V) (v : V)
    (safe : Safe H S p v) (move : ∀ j ∈ S, Near G (p j) (q j)) :
    ∃ w, Near G v w ∧ ∃ T, Reply true S T q v w ∧ Safe H T q w := by
  classical
  obtain ⟨few, free, loc⟩ := safe
  have away (j : I) (hj : j ∈ S) : q j ≠ v := by
    intro e
    exact free j hj (e ▸ move j hj)
  rcases loc with point | ⟨a, ha, i, rfl⟩ | ⟨w, hw, vw, far⟩
  · obtain ⟨i, light⟩ := H.thin point S q few
    have go : Near G v (H.line v i) := Or.inr (H.post v point i)
    have loc : ∃ a ∈ H.points, ∃ j, H.line v i = H.line a j := ⟨v, point, i, rfl⟩
    by_cases occ : ∃ j ∈ S, q j = H.line v i
    · obtain ⟨j, hj, h⟩ := occ
      have hzone := H.contains v point i (q j) (away j hj) (Or.inl h)
      refine ⟨H.line v i, go, S.erase j, Or.inr ⟨rfl, (H.post v point i).ne, j, hj, h, rfl⟩,
        lt_of_le_of_lt (card_le_card (erase_subset j S)) few, ?_, Or.inr (Or.inl loc)⟩
      intro b hb near
      obtain ⟨ne, mem⟩ := mem_erase.mp hb
      exact ne (light b mem (H.contains v point i (q b) (away b mem) near) j hj hzone)
    by_cases guard : ∃ j ∈ S, Near G (q j) (H.line v i)
    · obtain ⟨j, hj, near⟩ := guard
      have fixed := H.contains v point i (q j) (away j hj) near
      obtain ⟨w, hw, ⟨x, vx, xw⟩, far⟩ := H.branch point S q few i away (by
        intro b hb hz
        have : b = j := light b hb hz j hj fixed
        subst b
        exact ⟨near,fun e => occ ⟨j,hj,e⟩⟩)
      exact ⟨x,vx,S,Or.inl rfl,few,fun b hb near' => far b hb ⟨x,near',xw⟩,
        Or.inr (Or.inr ⟨w,hw,xw,far⟩)⟩
    exact ⟨H.line v i,go,S,Or.inl rfl,few,fun j hj near => guard ⟨j,hj,near⟩,
      Or.inr (Or.inl loc)⟩
  · obtain ⟨w,hw,edge,h⟩ := H.exit ha S q few i away
    exact ⟨w, edge, S, Or.inl rfl, few, h, Or.inl hw⟩
  · exact ⟨w,vw,S,Or.inl rfl,few,fun j hj near => far j hj ⟨q j, move j hj, near⟩,Or.inl hw⟩

theorem Shelter.evade (H : Shelter G k) {S : Finset I} {p : I → V} {v : V}
    (win : Win G true S p v) : ¬ Safe H S p v := by
  induction win with
  | take i hi near => exact fun safe => safe.2.1 i hi near
  | @play S p v q move _ ih =>
    intro safe
    obtain ⟨w, edge, T, ans, h⟩ := H.escape S p q v safe move
    exact ih w edge T ans h

theorem Shelter.lower (H : Shelter G k) (j : ℕ) (hj : j < 2*k) : ¬ Wins G true j := by
  rintro ⟨p,h⟩
  have small : (univ : Finset (Fin j)).card < 2*k := by simpa using hj
  obtain ⟨v,hv,clear⟩ := H.opening univ p small
  exact H.evade (h v) ⟨small,clear,Or.inl hv⟩

theorem Shelter.both (H : Shelter G k) (ordinary : Wins G false k) :
    Exact G false k ∧ Exact G true (2*k) := thresholds ordinary H.lower

end Backup

#print axioms Backup.Safe
#print axioms Backup.Shelter.escape
#print axioms Backup.Shelter.evade
#print axioms Backup.Shelter.lower
#print axioms Backup.Shelter.both
