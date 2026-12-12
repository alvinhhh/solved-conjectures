import PaddedGame

/-! Strict comparisons and separated capture balls survive the change of metric. -/

noncomputable section
namespace FiveCenters.Padded

variable {t m : ℕ} {A : ℝ} {C : Finset Pt} {E : Finset (Base t)}
  {V : List Pt} {U : List (Person t)} {p y c : Pt}

private theorem own_small (x : Base t) (i : ℕ) : cost m (x,i) x ≤ 1 := by
  cases x <;> by_cases hi : i = 0 <;>
    simp [cost,dist,root,delta,(d_zero (m := m) _ _).mpr rfl, hi]

private theorem scale_positive (m : ℕ) : 0 < scale m := Nat.succ_pos _

private theorem cost_far {x z : Base t} (i : ℕ) (hne : x ≠ z) :
    scale m ≤ cost m (x,i) z := by
  have hd : 0 < delta m x z := by
    cases x <;> cases z <;> simp_all [delta, Nat.pos_iff_ne_zero, d_zero]
  exact le_trans (Nat.le_mul_of_pos_right _ hd) (le_max_left _ _)

theorem favorite (hA : 1 ≤ A) {x : Base t} (hx : x ∈ E) (i : ℕ) (z : Base t) :
    ¬ WantsK m A E z (x,i) := by
  intro h
  have hsmall : cost m (x,i) x ≤ cost m (x,i) z := by
    by_cases he : x = z
    · rw [he]
    exact (own_small _ _).trans ((scale_positive m).trans_le (cost_far i he))
  have hle : (cost m (x,i) x : ℝ) ≤ cost m (x,i) z := by exact_mod_cast hsmall
  exact (h x hx).not_ge (hle.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hA))

private theorem strict_own (hA : 1 ≤ A) (ha : A < (m:ℝ) + 1)
    {x z : Base t} (i : ℕ) (hne : x ≠ z) :
    A * (cost m (x,i) x : ℝ) < cost m (x,i) z := by
  have hu : (cost m (x,i) x : ℝ) ≤ 1 := by exact_mod_cast own_small _ _
  have hl : ((scale m : ℕ) : ℝ) ≤ cost m (x,i) z := by exact_mod_cast cost_far i hne
  have hs : A < (scale m : ℝ) := by simpa [scale] using ha
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith : 0 ≤ A) hu) (hs.trans_le hl)

private theorem base_cost (i : ℕ) (h : p ≠ y) :
    cost m ((Sum.inl p : Base t), i) (Sum.inl y) = scale m * d m p y := by
  have hd : 0 < d m p y := Nat.pos_of_ne_zero (mt (d_zero _ _).mp h)
  have one : 1 ≤ scale m * d m p y := Nat.mul_pos (scale_positive m) hd
  change max (scale m * d m p y) (if i = 0 then 0 else 1) = _
  apply max_eq_left
  by_cases hi : i = 0 <;> simp [hi, one]

private theorem compare (hA : 1 ≤ A) (ha : A < (m:ℝ) + 1) (p y c : Pt) (i : ℕ) :
    (A * (cost m ((Sum.inl p : Base t),i) (.inl y) : ℝ) <
      cost m ((Sum.inl p : Base t),i) (.inl c)) ↔ A * (d m p y : ℝ) < d m p c := by
  by_cases hc : p = c
  · subst c
    have hno := favorite (m := m) hA (E := ({Sum.inl p} : Finset (Base t)))
      (Finset.mem_singleton_self _) i (.inl y)
    simp only [WantsK, Finset.mem_singleton, forall_eq] at hno
    rw [iff_false_intro hno, (d_zero (m := m) p p).mpr rfl, Nat.cast_zero]
    exact iff_of_false id (not_lt.mpr (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
  by_cases hy : p = y
  · subst y
    have hd : 0 < d m p c := Nat.pos_of_ne_zero (mt (d_zero _ _).mp hc)
    refine iff_of_true (strict_own hA ha i (by simpa using hc)) ?_
    rw [(d_zero (m := m) p p).mpr rfl, Nat.cast_zero, mul_zero]
    exact_mod_cast hd
  rw [base_cost i hy, base_cost i hc, Nat.cast_mul, Nat.cast_mul, mul_left_comm]
  exact mul_lt_mul_iff_right₀ (by exact_mod_cast scale_positive m)

private theorem left_below_pad (i : ℕ) (j : Fin t) (hp : Valid m p) (hc : Valid m c) :
    cost m ((Sum.inl p : Base t), i) (.inl c) ≤ cost m ((Sum.inl p : Base t), i) (.inr j) := by
  apply max_le_max_right
  exact Nat.mul_le_mul_left _ ((d_span hp hc).trans (Nat.le_succ _))

theorem compare_votes (hA : 1 ≤ A) (ha : A < (m:ℝ) + 1)
    (hc : ∀ c ∈ C, Site m c) (hn : C.Nonempty) {v : Person t} (hv : ok m v.1) (y : Pt) :
    WantsK m A (embed t C) (.inl y) v ↔ onLeft (Wants m A C y) v := by
  rcases v with ⟨p|j,i⟩
  · change _ ↔ Wants m A C y p
    constructor
    · exact fun h c hmem => (compare (t := t) hA ha p y c i).mp
        (h (.inl c) (embed_left.mpr hmem))
    intro h z hz
    cases z with
    | inl c => exact (compare hA ha p y c i).mpr (h _ (embed_left.mp hz))
    | inr j =>
      obtain ⟨c, hmem⟩ := hn
      have vc : Valid m c := site_ok (t := t) (y := .inl c) (hc c hmem)
      exact lt_of_lt_of_le ((compare (t := t) hA ha p y c i).mpr (h _ hmem))
        (Nat.cast_le.mpr (left_below_pad i j (p := p) hv vc))
  · exact iff_false_intro (favorite hA embed_right i _)

theorem Rep.fair (hA : 1 ≤ A) (ha : A < (m:ℝ)+1) (r : Rep m V U)
    (hc : ∀ c ∈ C, Site m c) (hn : C.Nonempty) :
    FairK m A U (embed t C) ↔ Fair m A V C := by
  have hleft (y : Pt) :
      (5+t) * tally U (WantsK m A (embed t C) (.inl y)) < U.length ↔
      5 * cnt V (Wants m A C y) < V.length := by
    have he : tally U (WantsK m A (embed t C) (.inl y)) =
        tally U (onLeft (Wants m A C y)) :=
      tally_congr fun v hv => compare_votes hA ha hc hn (r.good v hv).1 y
    rw [he, r.left, r.len, quota_equiv]
  refine ⟨fun h y hy => (hleft y).mp (h _ hy), ?_⟩
  rintro h (y|j) hy
  · exact (hleft y).mpr (h y hy)
  · have hzero : tally U (WantsK m A (embed t C) (.inr j)) = 0 := by
      apply tally_zero
      intro v _ hbad
      exact (hbad _ embed_right).not_ge (le_mul_of_one_le_left (Nat.cast_nonneg _) hA)
    rw [hzero, mul_zero, r.len]
    exact Nat.add_pos_left r.nonempty _

theorem Rep.forces (hA : 1 ≤ A) (ha : A < (m:ℝ)+1) (r : Rep m V U)
    (hf : FairK m A U E) (j : Fin t) : Sum.inr j ∈ E := by
  by_contra hmiss
  have sub : tally U (fun v => v.1 = .inr j) ≤ tally U (WantsK m A E (.inr j)) := by
    refine tally_mono ?_
    rintro ⟨b,i⟩ _ (hb : b = .inr j) z hz
    subst b
    exact strict_own hA ha i (by rintro rfl; contradiction)
  have hlt := lt_of_le_of_lt (Nat.mul_le_mul_left (5+t) sub) (hf (.inr j) trivial)
  rw [r.right, r.len, quota_equiv] at hlt
  unfold q at hlt
  omega

#print axioms favorite
#print axioms compare_votes
#print axioms Rep.fair
#print axioms Rep.forces

end FiveCenters.Padded
end

/-! A fair response on the larger space projects to a legal base response. -/
noncomputable section
namespace FiveCenters.Padded
open Finset

variable {t m : ℕ} {A : ℝ} {C T : Finset Pt} {E : Finset (Base t)}
  {V : List Pt} {U : List (Person t)} {p y : Pt}

private theorem further {a b : ℕ} (hm : 0 < m) (h : a < b) :
    max (scale m * a) 1 < scale m * b := by
  have h1 : 1 < scale m := by unfold scale; omega
  exact max_lt (Nat.mul_lt_mul_of_pos_left h (by omega))
    (h1.trans_le (Nat.le_mul_of_pos_right _ (by omega)))

theorem Rep.protect (hm : 0 < m) (r : Rep m V U) (hy : Site m y)
    (h : Protected m V T y) : ProtectedK m U (embed t T) (.inl y) := by
  obtain ⟨s, hs⟩ := h
  let R := max (scale m * min s (span m)) 1
  have hvy : Valid m y := site_ok (t := t) (y := .inl y) hy
  have sub : tally U (onLeft (Inside m T y s)) ≤
      tally U (InsideK m (embed t T) (.inl y) R) := by
    apply tally_mono
    rintro ⟨p|j,i⟩ hv hi
    · change Inside m T y s p at hi
      have hd := min_le_right s (span m)
      constructor
      · change max (scale m * d m p y) (if i = 0 then 0 else 1) ≤ R
        refine max_le_max (Nat.mul_le_mul_left _ (le_min hi.1 (d_span (r.good _ hv).1 hvy))) ?_
        by_cases h : i = 0 <;> simp [h]
      · rintro (c|j) hc hne
        · have hh : min s (span m) < d m p c :=
            lt_of_le_of_lt (min_le_left _ _) (hi.2 c (embed_left.mp hc) (by simpa using hne))
          exact lt_of_lt_of_le (further hm hh) (le_max_left _ _)
        · exact lt_of_lt_of_le (further hm (Nat.lt_succ_of_le hd)) (le_max_left _ _)
    · exact False.elim hi
  rw [r.left] at sub
  refine ⟨R, le_trans ?_ (Nat.mul_le_mul_left _ sub)⟩
  rw [r.len]
  exact not_lt.mp fun hn => hs.not_gt ((quota_equiv _ _ _).mp hn)

theorem Rep.extract (hA : 1 ≤ A) (ha : A < (m:ℝ)+1) (r : Rep m V U)
    (h : Admissible m A U E) : ∃ D : Finset Pt, E = embed t D := by
  classical
  let D := (valid_finite m).toFinset.filter fun p => Sum.inl p ∈ E
  refine ⟨D, ?_⟩
  ext z
  cases z with
  | inl p =>
    simp only [embed_left, D, mem_filter]
    exact ⟨fun hp => ⟨(valid_finite m).mem_toFinset.mpr (site_ok (h.2.1 _ hp)), hp⟩,
      fun hp => hp.2⟩
  | inr j => exact iff_of_true (r.forces hA ha h.2.2 j) embed_right

theorem Rep.project (hm : 0 < m) (hA : 1 ≤ A) (ha : A < (m:ℝ)+1) (r : Rep m V U)
    (hsize : C.card = 5) (hc : ∀ c ∈ C, Site m c)
    (he : Admissible m A U E) (hstep : UpdateK m A U (embed t C) E) :
    ∃ D : Finset Pt, E = embed t D ∧ Update m A V C D := by
  rcases hstep with h | ⟨hf, y, hy, hsub, hret⟩
  · exact ⟨C, h, Or.inl rfl⟩
  have hn : C.Nonempty := card_pos.mp (by omega)
  have hbase : ¬ Fair m A V C := fun h => hf ((r.fair hA ha hc hn).mpr h)
  cases y with
  | inr j =>
    rw [insert_eq_of_mem embed_right] at hsub
    have hle : (embed t C).card ≤ E.card := by rw [embed_card, he.1, hsize]
    exact ⟨C, eq_of_subset_of_card_le hsub hle, Or.inl rfl⟩
  | inl y =>
    obtain ⟨D, rfl⟩ := r.extract hA ha he
    rw [← embed_insert] at hsub hret
    refine ⟨D, rfl, Or.inr ⟨hbase, y, hy, ?_, ?_⟩⟩
    · exact fun p hp => embed_left.mp (hsub (embed_left.mpr hp))
    intro p hp hprot
    have hsite : Site m p := (mem_insert.mp hp).elim (fun e => e.symm ▸ (show Site m y from hy)) (hc p)
    exact embed_left.mp (hret _ (embed_left.mpr hp) (r.protect hm hsite hprot))

#print axioms Rep.protect
#print axioms Rep.extract
#print axioms Rep.project

end FiveCenters.Padded
end

/-! Synchronizing the compulsory sites before an arrival. -/

noncomputable section
namespace FiveCenters.Padded

open scoped Classical

variable {t m H : ℕ} {A : ℝ} {U : List (Person t)} {C : Finset Pt}

private theorem freshCopy (good : ∀ v ∈ U, legal m U.length v)
    (nd : U.Nodup) (space : U.length + 1 ≤ H) {x : Base t} (hx : ok m x) :
    let v : Person t := (x, U.length + 1)
    legal m H v ∧ v ∉ U ∧ (∀ w ∈ v :: U, legal m (v :: U).length w) ∧
      (v :: U).Nodup := by
  let v : Person t := (x, U.length + 1)
  have hf : v ∉ U := fun h => Nat.not_succ_le_self _ (good v h).2
  refine ⟨⟨hx, space⟩, hf, ?_, List.nodup_cons.mpr ⟨hf, nd⟩⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact ⟨hx, le_rfl⟩
  · exact ⟨(good w h).1, Nat.le_succ_of_le (good w h).2⟩

private theorem addCopies (good : ∀ v ∈ U, legal m U.length v) (nd : U.Nodup)
    (s : Safe m H A U (embed t C))
    (quiet : ∀ j : Fin t, ∀ i : ℕ, ∀ y : Base t, ¬ WantsK m A (embed t C) y (.inr j, i))
    (J : List (Fin t)) (unique : J.Nodup) (space : U.length + J.length ≤ H) :
    ∃ L : List (Person t), Safe m H A L (embed t C) ∧
      (∀ v ∈ L, legal m L.length v) ∧ L.Nodup ∧ L.length = U.length + J.length ∧
      (∀ P, tally L (onLeft P) = tally U (onLeft P)) ∧
      ∀ j : Fin t, tally L (fun v => v.1 = Sum.inr j) =
        tally U (fun v => v.1 = Sum.inr j) + if j ∈ J then 1 else 0 := by
  induction J with
  | nil => exact ⟨U, s, good, nd, rfl, fun _ => rfl, fun j => by simp⟩
  | cons i J ih =>
    obtain ⟨hi, hJ⟩ := List.nodup_cons.mp unique
    rw [List.length_cons] at space
    obtain ⟨L, sl, gl, nl, len, left, right⟩ := ih hJ (by omega)
    let v : Person t := (.inr i, L.length + 1)
    obtain ⟨hv, hf, gv, nv⟩ := freshCopy gl nl (H := H) (by omega) (x := .inr i) trivial
    have fair : FairK m A (v :: L) (embed t C) := by
      intro y hy
      rw [tally_cons, ite_eq_right (quiet i (L.length + 1) y), Nat.add_zero, List.length_cons]
      exact Nat.lt_succ_of_lt (sl.admissible.2.2 y hy)
    refine ⟨v :: L, sl.quiet hv hf fair, gv, nv, ?_, ?_, ?_⟩
    · rw [List.length_cons, List.length_cons, len, Nat.add_assoc]
    · intro P
      rw [tally_cons, left P]
      simp [v, onLeft]
    · intro j
      rw [tally_cons, right j]
      by_cases h : j = i
      · subst j
        simp [v, hi]
      · simp [v, h, Ne.symm h]

theorem Rep.advance {t m H : ℕ} {A : ℝ} {V : List Pt} {U : List (Person t)}
    {C : Finset Pt} {p : Pt} (r : Rep m V U) (s : Safe m H A U (embed t C))
    (quiet : ∀ j : Fin t, ∀ i : ℕ, ∀ y : Base t, ¬ WantsK m A (embed t C) y (.inr j, i))
    (space : U.length + t + 1 ≤ H) (hp : Valid m p) :
    ∃ W E, Rep m (p :: V) W ∧ Safe m H A W E ∧ UpdateK m A W (embed t C) E := by
  obtain ⟨J, nd, bound, size, inc⟩ : ∃ J : List (Fin t), J.Nodup ∧ J.length ≤ t ∧
      U.length + J.length = V.length + t * q (V.length + 1) ∧
      ∀ j : Fin t, q V.length + (if j ∈ J then 1 else 0) = q (V.length + 1) := by
    by_cases h : q (V.length + 1) = q V.length
    · exact ⟨[], List.nodup_nil, Nat.zero_le _, by simp [h, r.len], fun _ => by simp [h]⟩
    · have step : q (V.length + 1) = q V.length + 1 := by unfold q at *; omega
      refine ⟨(Finset.univ : Finset (Fin t)).toList, Finset.nodup_toList _, by simp, ?_, ?_⟩
      · simp [r.len, step, Nat.mul_add, Nat.add_assoc]
      · intro j
        simp [step]
  obtain ⟨L, sl, gl, nl, len, left, right⟩ := addCopies r.good r.distinct s quiet J nd (by omega)
  obtain ⟨hv, hf, gv, nv⟩ := freshCopy gl nl (H := H) (by omega) (x := .inl p) hp
  obtain ⟨E, safe, upd⟩ := sl.next hv hf
  refine ⟨(.inl p, L.length + 1) :: L, E, ?_, safe, upd⟩
  refine ⟨Nat.succ_pos _, ?_, gv, nv, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hp
    · exact r.valid x h
  · rw [List.length_cons, List.length_cons, len, size, Nat.add_right_comm]
  · intro P
    rw [tally_cons, left P, r.left P, cnt_cons]
    rfl
  · intro j
    rw [tally_cons, right j, r.right j, inc j]
    simp

#print axioms Rep.advance

end FiveCenters.Padded
end

/-! The initial electorate has one voter at each compulsory site. -/

noncomputable section
namespace FiveCenters.Padded

open scoped Classical

private theorem seed_site (m : ℕ) : ∀ p ∈ seeds, Site m p := by
  simp [seeds, Site]

private theorem initial_site {t : ℕ} (m : ℕ) {y : Base t}
    (hy : y ∈ embed t seeds.toFinset) : site m y := by
  cases y with
  | inl p => exact seed_site m p (by simpa using hy)
  | inr _ => trivial

private theorem mem_initial {t : ℕ} {v : Person t} :
    v ∈ initial t ↔ ∃ y ∈ embed t seeds.toFinset, root y = v := by
  rcases v with ⟨p | j, i⟩ <;> simp [initial, root]

theorem initial_length (t : ℕ) : (initial t).length = 5 + t := by
  simp [initial, show seeds.length = 5 from rfl]

theorem initial_legal (t m H : ℕ) : ∀ v ∈ initial t, legal m H v := by
  intro v hv
  obtain ⟨y, hy, rfl⟩ := mem_initial.mp hv
  exact ⟨site_ok (initial_site m hy), Nat.zero_le H⟩

private theorem initial_nodup (t : ℕ) : (initial t).Nodup := by
  have hr : ((Finset.univ : Finset (Fin t)).toList.map
      (fun j => root (t := t) (.inr j))).Nodup :=
    Finset.nodup_toList _ |>.map (by intro i j; simp [root])
  simpa [initial, seeds, root] using hr

private theorem tally_map {α β : Type*} (L : List α) (f : α → β) (P : β → Prop) :
    tally (L.map f) P = tally L (fun v => P (f v)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, tally_cons, tally_cons, ih]

private theorem tally_eq_one {α : Type*} {L : List α} {x : α}
    (hd : L.Nodup) (hx : x ∈ L) : tally L (fun y => y = x) = 1 := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨hy, hd⟩ := List.nodup_cons.mp hd
    rw [tally_cons]
    by_cases h : y = x
    · subst y
      rw [tally_zero (P := fun v => v = x) (fun v hv he => hy (he ▸ hv))]
      simp
    · simp [ih hd (by simpa [Ne.symm h] using hx), h]

theorem initial_rep (t m : ℕ) : Rep m seeds (initial t) where
  nonempty := by decide
  valid := by simp [seeds, Valid]
  good := initial_legal t m _
  distinct := initial_nodup t
  len := by rw [initial_length]; simp [seeds, q]
  left P := by
    rw [initial, tally_append, tally_map, tally_map]
    rw [tally_zero (P := fun j : Fin t => onLeft P (root (Sum.inr j))) (by
      intro v _; exact id)]
    rw [Nat.add_zero]
    rfl
  right j := by
    rw [initial, tally_append, tally_map, tally_map]
    simp only [root, Sum.inl_ne_inr, Sum.inr.injEq]
    rw [tally_zero (P := fun _ : Pt => False) (fun _ _ => id), Nat.zero_add]
    exact tally_eq_one (Finset.nodup_toList _) (by simp)

theorem initial_forced {t m : ℕ} {A : ℝ} {E : Finset (Base t)}
    (h : Admissible m A (initial t) E) : E = embed t seeds.toFinset := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    by_contra he
    have hw : WantsK m A E y (root y) := by
      intro z hz
      have hne : root y ≠ root z := fun eq => he ((show y = z from congrArg Prod.fst eq).symm ▸ hz)
      have hp := Nat.pos_of_ne_zero (mt (dist_zero (m := m) _ _).mp hne)
      rw [cost, cost, (dist_zero _ _).mpr rfl, Nat.cast_zero, mul_zero]
      exact_mod_cast hp
    have hv := mem_initial.mpr ⟨y, hy, rfl⟩
    have ht : 0 < tally (initial t) (WantsK m A E y) := by
      unfold tally
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hv, decide_eq_true hw⟩)
    have hf := h.2.2 y (initial_site m hy)
    rw [initial_length] at hf
    exact hf.not_ge (by simpa using Nat.mul_le_mul_left (5 + t) ht)
  · rw [h.1, embed_card, List.toFinset_card_of_nodup (show seeds.Nodup by decide)]
    exact le_rfl

#print axioms initial_rep
#print axioms initial_length
#print axioms initial_legal
#print axioms initial_forced

end FiveCenters.Padded
end
