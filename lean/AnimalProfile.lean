import AnimalReorder
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! For any population profile, lattice animals correspond to arbitrary orders on the adjacent pairs. -/

namespace DirectedAnimals.Quota

open List Acute
open scoped Classical

variable {s : Finset ℤ} {P : Pops} {d : ℕ} {l r : List Site} {u v : List ℤ}
  {a : Orders P s d} {A : AtProfile d P}

theorem absent (c : ℤ) (h : u.count c = 0) :
    project c u = replicate (u.count (parRow c)) (parRow c) := by
  apply same_letters (project_par u c)
  intro y hy
  have v := (mem_filter.mp hy)
  exact (onPair_iff.mp v.2).resolve_right
    (fun eq => count_eq_zero.mp h (eq ▸ v.1))

theorem records.agree (hs : active P s) (f : records u a) (g : records v a) :
    agree u v := by
  intro c hc
  by_cases h : c ∈ s
  · exact (f.2 ⟨c,h⟩).trans (g.2 ⟨c,h⟩).symm
  have z : P c = 0 := Nat.eq_zero_of_not_pos fun e => h ((hs c).mpr ⟨hc,e⟩)
  rw [absent c ((f.1 c).trans z),absent c ((g.1 c).trans z),f.1,g.1]

theorem pops (o : ordered l) (e : l.toFinset = A.val) (y : ℤ) :
    (labels l).count y = P y := by
  rw [← pop_eq o,e,A.property.2]

noncomputable def readOrders (hs : active P s) (hd : 0 < d) (A : AtProfile d P) :
    Orders P s d := by
  let l := (list_exists A).choose
  have g : l.toFinset = A.val ∧ Pile l ∧ both d (labels l) := (list_exists A).choose_spec
  have v := pops g.2.1.order g.1
  intro c
  exact ⟨project c (labels l),(project_par _ _).trans (v _),
    (project_self _ _).trans (v _),
    (legal_iff _ _ _).mpr (g.2.2.ready hd c ((hs c).mp c.property).1)⟩

theorem reading (hs : active P s) (hd : 0 < d) (o : ordered l) (e : l.toFinset = A.val) :
    records (labels l) (readOrders hs hd A) := by
  obtain ⟨f,h,_⟩ := (list_exists A).choose_spec
  have same : l.Perm (list_exists A).choose := by
    apply (perm_ext_iff_of_nodup o.nodup h.order.nodup).mpr
    intro p
    rw [← mem_toFinset,← mem_toFinset,e,f]
  exact ⟨pops o e,fun c => ordered_project o h.order same c⟩

theorem readOrders_bijective (hs : active P s) (hd : 0 < d) (hp : 0 < P 0) :
    Function.Bijective (readOrders hs hd) := by
  constructor
  · intro A B h
    obtain ⟨l,hl,f,_⟩ := list_exists A
    obtain ⟨r,hr,g,_⟩ := list_exists B
    have b := reading hs hd f.order hl
    rw [h] at b
    exact Subtype.ext (hl.symm.trans ((same_pile f g
        (b.agree hs (reading hs hd g.order hr))).trans hr))
  · intro a
    obtain ⟨w,hw⟩ := records.exists hs a
    have h := (hw.ready hs).both
    obtain ⟨l,f,rfl⟩ := make_pile hd h
    let A : AtProfile d P := ⟨l.toFinset,from_list f h hp hw.1⟩
    have b := reading hs hd (A:=A) f.order rfl
    exact ⟨A,funext fun c => Subtype.ext ((b.2 c).symm.trans (hw.2 c))⟩

noncomputable def pairOrders (hs : active P s) (hd : 0 < d) (hp : 0 < P 0) :
    AtProfile d P ≃ Orders P s d :=
  Equiv.ofBijective _ (readOrders_bijective hs hd hp)

/-- Exact count directly from finite sets of sites, for every positive quota. -/
theorem profile_count (hs : active P s) (hd : 0 < d) (hp : 0 < P 0) :
    Nat.card (AtProfile d P) = ∏ y ∈ s, ways d (P (parRow y)) (P y) := by
  rw [Nat.card_congr (pairOrders hs hd hp),Nat.card_pi,
      ← Finset.prod_coe_sort s (fun y => ways d (P (parRow y)) (P y))]
  apply Finset.prod_congr rfl
  intro c _
  exact tape_count (par_ne c.val) d _ _

theorem realizable_count (hs : active P s) (hd : 0 < d) (hp : 0 < P 0)
    (A : AtProfile d P) : 0 < Nat.card (AtProfile d P) := by
  obtain ⟨l,e,h,b⟩ := list_exists A
  have eq := pops h.order e
  rw [profile_count hs hd hp]
  have pos (y : ℤ) (hy : y ∈ s) : 0 < ways d (P (parRow y)) (P y) := by
    obtain ⟨yn,yc⟩ := (hs y).mp hy
    rw [← eq] at yc
    obtain ⟨u,v,f⟩ := append_of_mem (count_pos_iff.mp yc)
    have e' := b.ready hd y yn u v f
    have big : d ≤ P (parRow y) := by
      rw [← eq,f,count_append]
      omega
    unfold ways
    rw [ite_eq_left big]
    split
    · decide
    · exact Nat.choose_pos (by omega)
  exact Finset.prod_pos pos

theorem finite_profile (hs : active P s) (hd : 0 < d) (hp : 0 < P 0) :
    Finite (AtProfile d P) := by
  by_cases h : Nonempty (AtProfile d P)
  · exact (Nat.card_pos_iff.mp (realizable_count hs hd hp h.some)).2
  have : IsEmpty (AtProfile d P) := not_nonempty_iff.mp h
  infer_instance

end DirectedAnimals.Quota
