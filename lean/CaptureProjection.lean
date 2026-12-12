import PaddedDefeat
import CaptureEvents

/-! The target-trigger construction stores arrivals in order. Project
deletions onto this list without changing any load or capture threshold. -/
noncomputable section
namespace FiveCenters.Padded
open scoped Classical
open ThreeCenters CaptureEvents

variable {t m n H : ℕ} {A : ℝ} {U : List (Person t)}
  {T D C O : Finset (Base t)} {W : Finset (Person t)}

theorem count_distinct {α : Type*} [DecidableEq α] {L : List α}
    (nd : L.Nodup) (P : α → Prop) [DecidablePred P] :
    tally L P = (L.toFinset.filter P).card := by
  have same : (L.filter fun v => @decide (P v) (Classical.propDecidable _)).toFinset = L.toFinset.filter P := by
    ext v
    simp
  rw [← same,List.toFinset_card_of_nodup (nd.filter _)]
  rfl

theorem project_events (tr : ThreeCenters.GCTrace (cost m) (threshold n (5+t)) T D O W)
    (nd : U.Nodup) (eq : W = U.toFinset) : GCTraceK m n T D U := by
  induction tr generalizing U with
  | stop small =>
    rw [eq,List.toFinset_card_of_nodup nd] at small
    exact .stop ((short_iff (by omega)).mp small)
  | @capture O W L a r pool kept sub taken _ early _ ih =>
    let p (v : Person t) := decide (v ∉ L)
    have he : L = (U.filter fun v => !p v).toFinset := by
      ext v
      simp [p]
      exact fun h => List.mem_toFinset.mp (eq ▸ sub h)
    refine .capture (r:=r) (List.filter_append_perm p U).symm pool kept ?_ ?_
      (ih (nd.filter _) he)
    · intro v hv
      simp [p] at hv
      exact taken v (by rw [eq]; exact List.mem_toFinset.mpr hv.1) hv.2
    · intro z hz hn s lt
      rw [count_distinct nd]
      apply (short_iff (by omega)).mp
      rw [← eq]
      exact early z hz hn s lt

theorem nearest_load (f : Person t → Base t) (z : Base t) :
    tally ((U.map fun v => (v,f v)).map Prod.snd) (fun a => a = z) =
      tally U (fun v => f v = z) := by
  induction U with
  | nil => rfl
  | cons u U ih =>
    rw [List.map_cons,List.map_cons,tally_cons,tally_cons,ih]

def TargetPolicy (m : ℕ) (A : ℝ) (V : List (Person t)) (C D : Finset (Base t)) :=
  D = C ∨ (¬ FairK m A V C ∧ ∃ y, site m y ∧
    CaptureEvents.choose (cost m) (5+t) V.toFinset (insert y C) D)

theorem project_policy (nd : U.Nodup) (h : TargetPolicy m A U C D) :
    ReactiveK m A U C D := by
  rcases h with rfl|⟨hf,y,hy,_,hd,step⟩
  · exact Or.inl rfl
  refine Or.inr ⟨hf,y,hy,hd,?_⟩
  rcases step with ⟨f,hf',hs⟩|⟨_,tr⟩
  · left
    intro z hz hn
    refine ⟨U.map fun v => (v,f v),⟨?_,?_⟩,?_⟩
    · simp [List.map_map,Function.comp_def]
    · intro e he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      exact hf' _ (List.mem_toFinset.mpr hv)
    · rw [nearest_load,count_distinct nd,← List.toFinset_card_of_nodup nd]
      exact hs z hz hn
  · right
    rw [List.toFinset_card_of_nodup nd] at tr
    exact project_events tr.trace nd rfl

theorem defeat_policy (h : DefeatK m H A (ReactiveK m A) U C) (nd : U.Nodup) :
    DefeatK m H A (TargetPolicy m A) U C := by
  induction h with
  | loss bad => exact .loss bad
  | insert p valid fresh _ ih =>
    have nh := List.nodup_cons.mpr ⟨fresh,nd⟩
    exact .insert p valid fresh (fun D hD => ih D (project_policy nh hD) nh)

/-- With the target trigger even the proposal is unconstrained in the
event of failure. All three deletions can be used in the same play. -/

theorem target_trigger (k : ℕ) (hk : 5 ≤ k) (A : ℝ) (hA : 1 ≤ A) :
    ∃ t m H : ℕ, 5 + t = k ∧ 0 < m ∧
      Set.Finite {p : Person t | legal m H p} ∧
      (∀ y : Base t, site m y → legal m H (root y)) ∧
      (initial t).length = k ∧ (initial t).Nodup ∧
      (∀ p ∈ initial t, legal m H p) ∧
      (∀ p q : Person t, dist m p q = 0 ↔ p = q) ∧
      (∀ p q : Person t, dist m p q = dist m q p) ∧
      (∀ p q r : Person t, legal m H p → legal m H q → legal m H r →
        dist m p r ≤ dist m p q + dist m q r) ∧
      ∀ E, DefeatK m H A (TargetPolicy m A) (initial t) E := by
  obtain ⟨t,m,H,he,hm,hf,hy,hi,nd,hp,hz,hs,ht,p⟩ := distinct_centers k hk A hA
  exact ⟨t,m,H,he,hm,hf,hy,hi,nd,hp,hz,hs,ht,fun E => defeat_policy (p E) nd⟩

end FiveCenters.Padded

#print axioms FiveCenters.Padded.count_distinct
#print axioms FiveCenters.Padded.project_events
#print axioms FiveCenters.Padded.nearest_load
#print axioms FiveCenters.Padded.TargetPolicy
#print axioms FiveCenters.Padded.project_policy
#print axioms FiveCenters.Padded.defeat_policy
#print axioms FiveCenters.Padded.target_trigger
