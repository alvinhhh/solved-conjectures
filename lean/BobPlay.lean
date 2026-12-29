import BobValues

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

/-- Pool moves leave the unopened parts unchanged. -/
def play_decode (ds : List ℤ) : Parts :=
  ↑(ds.filterMap fun d => if d = -2 then none else some (d + 2).toNat)

theorem play_perm {xs ys : List ℤ} (h : xs.Perm ys) :
    play_decode xs = play_decode ys :=
  Multiset.coe_eq_coe.mpr (h.filterMap _)

theorem play_delta (Q : List ℕ) (e : ℕ) (R : Parts) (hg : Good ((Q : Parts) + R)) :
    play_decode (delta Q e) = (Q : Parts) := by
  induction Q with
  | nil =>
    change play_decode (List.replicate e (-2)) = 0
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [List.replicate_succ]
      exact ih
  | cons r Q ih =>
    change Good ((r ::ₘ (Q : Parts)) + R) at hg
    rw [Multiset.cons_add] at hg
    have hr := hg r (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hg x (Multiset.mem_cons_of_mem hx))
    change play_decode (((r : ℤ) - 2) :: delta Q e) = r ::ₘ (Q : Parts)
    have hn : (r : ℤ) - 2 ≠ -2 := by omega
    simp only [play_decode, List.filterMap_cons, ite_eq_right hn, sub_add_cancel,
      Int.toNat_natCast, ← Multiset.cons_coe]
    exact congrArg (Multiset.cons r) ht

theorem play_step (s : Scores) (p d : ℤ) (ds : List ℤ) (R : Parts)
    (hp : 0 ≤ p) (hd : -2 ≤ d) (ha : d = -2 → 0 < p)
    (hg : Good (play_decode (d :: ds) + R)) :
    Good (play_decode ds + R) ∧
    s.A (play_decode (d :: ds) + R) p.toNat ≤
      s.B (play_decode ds + R) (p + d + 1).toNat := by
  by_cases he : d = -2
  · have hpos := ha he
    subst d
    change Good (play_decode ds + R) at hg
    refine ⟨hg, ?_⟩
    rw [show p.toNat = (p + -2 + 1).toNat + 1 by omega]
    exact s.a_pool _ _ hg
  · have hcons : play_decode (d :: ds) + R =
        (d + 2).toNat ::ₘ (play_decode ds + R) := by
      simp only [play_decode, List.filterMap_cons, ite_eq_right he, ← Multiset.cons_coe,
        Multiset.cons_add]
    rw [hcons] at hg ⊢
    have ht : Good (play_decode ds + R) :=
      fun x hx => hg x (Multiset.mem_cons_of_mem hx)
    rw [show (p + d + 1).toNat = p.toNat + ((d + 2).toNat - 1) by omega]
    exact ⟨ht, s.a_open _ _ _ (by omega) ht⟩

/-- Charge the missing reply on the left when play ends with Bob at zero. -/
theorem play_bound (s : Scores) (pool : Pool s) (R : Parts) (hne : R ≠ 0)
    {p q : ℤ} {ds : List ℤ} (h : BobSchedule.Plays p ds q)
    (hg : Good (play_decode ds + R)) :
    s.A (play_decode ds + R) p.toNat + (if q = -1 then 1 else 0) ≤
      ds.length + (if q = -1 then s.B R 0 else s.A R q.toNat) := by
  induction h with
  | empty p hp =>
    have hn : p ≠ -1 := by omega
    simp [hn, play_decode]
  | @reply p d q ds hp hd ha hb _ ih =>
    obtain ⟨ht, hs⟩ := play_step s p d ds R hp hd ha hg
    have hn : play_decode ds + R ≠ 0 := by
      intro hz
      have hc := congrArg Multiset.card hz
      rw [Multiset.card_add, Multiset.card_zero] at hc
      exact hne (Multiset.card_eq_zero.mp (by omega))
    rw [show (p + d + 1).toNat = (p + d).toNat + 1 by omega, pool _ _ ht hn] at hs
    have hi := ih ht
    rw [List.length_cons]
    omega
  | @exhaust p d ha =>
    have hs := (play_step s p d [] R (by omega) (by omega) (by omega) hg).2
    rw [show (p + d + 1).toNat = 0 by omega] at hs
    have hz : play_decode [] + R = R := zero_add R
    rw [hz] at hs
    simp only [ite_true, List.length_singleton]
    omega

theorem play_delta_eq (Q : List ℕ) (e : ℕ) :
    delta Q e = Q.map (fun r : ℕ => (r : ℤ) - 2) ++ List.replicate e (-2) := by
  induction Q with
  | nil => rfl
  | cons r Q ih => exact congrArg (List.cons ((r : ℤ) - 2)) ih

theorem play_order (s : Scores) (pool : Pool s) (Q : List ℕ) (e p : ℕ) (q : ℤ)
    (R : Parts) (hg : Good ((Q : Parts) + R)) (hne : R ≠ 0)
    (hq : -1 ≤ q) (eq : (p : ℤ) + (delta Q e).sum = q) :
    s.A ((Q : Parts) + R) p + (if q = -1 then 1 else 0) ≤
      Q.length + e + (if q = -1 then s.B R 0 else s.A R q.toNat) := by
  have hd : ∀ d ∈ delta Q e, -2 ≤ d := by
    intro d hm
    rw [play_delta_eq] at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
      omega
    · have := (List.mem_replicate.mp hm).2
      omega
  obtain ⟨ds, hperm, hplay⟩ := BobSchedule.schedule p q (delta Q e) hd (by omega) hq eq
  have hdec := (play_perm hperm).symm.trans (play_delta Q e R hg)
  have h := play_bound s pool R hne hplay (by rwa [hdec])
  rw [hdec, Int.toNat_natCast, ← hperm.length_eq] at h
  simpa only [play_delta_eq, List.length_append, List.length_map, List.length_replicate] using h

theorem play_schedule (s : Scores) (pool : Pool s) (rush : Rush s) : Exhaust s ∧ Resume s := by
  constructor
  · intro Q e p R hg hne eq
    have h := play_order s pool Q e p (-1) R hg hne (by omega) eq
    simp only [ite_true] at h
    omega
  · intro Q e p q R hg eq
    by_cases hz : R = 0
    · subst R
      have h := rush _ p hg
      rw [add_zero, Multiset.coe_card] at h
      rw [add_zero]
      omega
    · have h := play_order s pool Q e p q R hg hz (by omega) eq
      have hn : (q : ℤ) ≠ -1 := by omega
      simpa only [ite_eq_right hn, add_zero, Int.toNat_natCast] using h

end BobGame
