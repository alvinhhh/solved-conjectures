import AffineDefs
import Mathlib.Tactic.Module
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Algebra.Module.Torsion.Free

open Cardinal
universe u
namespace AffineTiles
variable {K E : Type u} [Field K] [AddCommGroup E] [Module K E]
variable {U V A : Set E} {a b c d z w x : E}

private def Outside (K : Type u) [Field K] [Module K E] (z a b c : E) : Prop :=
  ∀ i j k : K, i + j + k = 1 → z ≠ i • a + j • b + k • c

private lemma Outside.zero (ho : Outside K z a b c) {l i j k : K}
    (hs : i + j + k = l) (he : l • z = i • a + j • b + k • c) : l = 0 := by
  by_contra hl
  apply ho (l⁻¹*i) (l⁻¹*j) (l⁻¹*k)
  · rw [← mul_add, ← mul_add, hs, inv_mul_cancel₀ hl]
  · rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← he, inv_smul_smul₀ hl]

lemma Avoid.notMem (h : Avoid K A z) : z ∉ A := by
  intro hz
  exact h z hz z hz z hz 1 0 0 (by simp) (by simp)

lemma Packing.swap (h : Packing K U V) : Packing K V U := by
  refine ⟨h.1.symm, ?_⟩
  intro a ha b hb c hc d hd s t he
  obtain ⟨hst, hbd, hac⟩ := h.2 b hb a ha d hd c hc (1-s) (1-t) (by
    simpa only [sub_sub_cancel, add_comm] using he)
  exact ⟨sub_right_inj.mp hst, fun hs ↦ hac (by simpa using hs),
    fun hs ↦ hbd (sub_ne_zero.mpr (Ne.symm hs))⟩

private lemma new_old (h : Packing K U V)
    (ho : ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ V, Outside K z a b c)
    (hb : b ∈ V) (hc : c ∈ U) (hd : d ∈ V) {s t : K}
    (he : s • z + (1-s) • b = t • c + (1-t) • d) :
    s = 0 ∧ t = 0 ∧ b = d := by
  have hs : s = 0 := (ho c hc b hb d hd).zero
    (i := t) (j := s-1) (k := 1-t) (by ring) (by
      calc
        _ = (s • z + (1-s) • b) - (1-s) • b := by module
        _ = _ := by rw [he]; module)
  subst s
  obtain ⟨ht, -, hbd⟩ := h.2 c hc b hb c hc d hd 0 t (by simpa using he)
  exact ⟨rfl, ht.symm, hbd zero_ne_one⟩

private lemma addLeft (h : Packing K U V) (hu : U.Nonempty)
    (ho : ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ V, Outside K z a b c) :
    Packing K (insert z U) V := by
  obtain ⟨u, hu⟩ := hu
  constructor
  · apply Set.disjoint_left.mpr
    intro a ha hb
    rcases ha with rfl | ha
    · exact ho u hu _ hb _ hb 0 1 0 (by simp) (by simp)
    · exact Set.disjoint_left.mp h.1 ha hb
  intro a ha b hb c hc d hd s t he
  rcases Set.mem_insert_iff.mp ha with ha | ha <;> rcases Set.mem_insert_iff.mp hc with hc | hc
  all_goals try subst a
  all_goals try subst c
  · have hst : s - t = 0 := (ho u hu b hb d hd).zero
      (i := 0) (j := s-1) (k := 1-t) (by ring) (by
        calc
          _ = (s • z + (1-s) • b) - t • z - (1-s) • b := by module
          _ = _ := by rw [he]; module)
    obtain rfl := sub_eq_zero.mp hst
    exact ⟨rfl, fun _ ↦ rfl, fun hs ↦ smul_right_injective E
      (sub_ne_zero.mpr (Ne.symm hs)) (add_left_cancel he)⟩
  · obtain ⟨rfl, rfl, hbd⟩ := new_old h ho hb hc hd he
    exact ⟨rfl, fun hn ↦ (hn rfl).elim, fun _ ↦ hbd⟩
  · obtain ⟨rfl, rfl, hdb⟩ := new_old h ho hd ha hb he.symm
    exact ⟨rfl, fun hn ↦ (hn rfl).elim, fun _ ↦ hdb.symm⟩
  · exact h.2 a ha b hb c hc d hd s t he

private lemma cross_outside (hx : ¬ Covers K U V x) {r : K} (hr : r ≠ 1)
    (ha : a ∈ U) (hb : b ∈ V) (ho : Outside K z b a x) :
    Outside K (r • z + (1-r) • x) b z a := by
  intro i j k hs he
  have hrj : r - j = 0 := ho.zero (i := i) (j := k) (k := r-1) (by
    calc
      i + k + (r-1) = r - j + (i + j + k - 1) := by ring
      _ = r - j := by rw [hs]; ring) (by
    calc
      _ = (r • z + (1-r) • x) - j • z - (1-r) • x := by module
      _ = _ := by rw [he]; module)
  obtain rfl := sub_eq_zero.mp hrj
  have hr' : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have hxe : (1-r) • x = k • a + i • b := by
    calc
      _ = (r • z + (1-r) • x) - r • z := by module
      _ = _ := by rw [he]; module
  have hsum : (1-r)⁻¹ * k + (1-r)⁻¹ * i = 1 := by
    rw [← mul_add, show k + i = 1-r by
      calc
        _ = i + r + k - r := by ring
        _ = 1-r := by rw [hs], inv_mul_cancel₀ hr']
  apply hx
  refine ⟨a, ha, b, hb, (1-r)⁻¹ * k, ?_⟩
  rw [show 1 - (1-r)⁻¹ * k = (1-r)⁻¹ * i from sub_eq_of_eq_add' hsum.symm,
    mul_smul, mul_smul, ← smul_add, ← hxe, inv_smul_smul₀ hr']

private lemma addBoth (h : Packing K U V) (hu : U.Nonempty) (hv : V.Nonempty)
    (hx : ¬ Covers K U V x) {r : K} (hr : r ≠ 1)
    (hz : Avoid K (insert x (U ∪ V)) z)
    (hw : Avoid K (U ∪ V) (r • z + (1-r) • x)) :
    Packing K (insert z U) (insert (r • z + (1-r) • x) V) := by
  have hl : Packing K (insert z U) V := addLeft h hu (by
    intro a ha b hb c hc
    exact hz a (.inr (.inl ha)) b (.inr (.inr hb)) c (.inr (.inr hc)))
  apply Packing.swap
  apply addLeft hl.swap hv
  intro b hb a ha c hc
  have hcross : ∀ d ∈ U, Outside K (r • z + (1-r) • x) b z d :=
    fun d hd ↦ cross_outside hx hr hd hb
      (hz b (.inr (.inr hb)) d (.inr (.inl hd)) x (.inl rfl))
  rcases Set.mem_insert_iff.mp ha with ha | ha <;> rcases Set.mem_insert_iff.mp hc with hc | hc
  all_goals try subst a
  all_goals try subst c
  · obtain ⟨d, hd⟩ := hu
    intro i j k hs he
    exact hcross d hd i (j+k) 0 (by rw [add_zero, ← add_assoc, hs]) (by rw [he]; module)
  · exact hcross c hc
  · intro i j k hs he
    exact hcross a ha i k j (by rw [add_right_comm, hs]) (by rw [he]; module)
  · exact hw b (.inr hb) a (.inl ha) c (.inl hc)

private lemma choosePair [Infinite E] (h : HasRoom K E) (hA : #A < #E)
    (x : E) (r : K) (hr : r ≠ 0) :
    ∃ z : E, Avoid K (insert x A) z ∧ Avoid K A (r • z + (1-r) • x) := by
  let f : E → E := fun y ↦ r⁻¹ • (y - (1-r) • x)
  have hsmall : #((insert x A) ∪ (f '' A) : Set E) < #E :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt (aleph0_le_mk E)
      (mk_insert_le.trans_lt (add_lt_of_lt (aleph0_le_mk E) hA
        (one_lt_aleph0.trans_le (aleph0_le_mk E)))) (mk_image_le.trans_lt hA))
  obtain ⟨z, hz⟩ := h _ hsmall
  refine ⟨z, fun a ha b hb c hc ↦ hz a (.inl ha) b (.inl hb) c (.inl hc), ?_⟩
  intro a ha b hb c hc i j k hs he
  apply hz (f a) (.inr ⟨a, ha, rfl⟩) (f b) (.inr ⟨b, hb, rfl⟩)
    (f c) (.inr ⟨c, hc, rfl⟩) i j k hs
  calc
    _ = f (r • z + (1-r) • x) := by simp [f, inv_smul_smul₀ hr]
    _ = r⁻¹ • ((i • a + j • b + k • c) - (i+j+k) • ((1-r) • x)) := by
      rw [he, hs, one_smul]
    _ = _ := by unfold f; module

theorem canExtend [Infinite E] (h : HasRoom K E) (r : K) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    CanExtend K E := by
  intro U V hu hv hp hsmall x hx
  obtain ⟨z, hz, hw⟩ := choosePair h hsmall x r hr0
  let w := r • z + (1-r) • x
  refine ⟨z, w, fun hzu ↦ hz.notMem (.inr (.inl hzu)), fun hwv ↦ hw.notMem (.inr hwv),
    addBoth hp hu hv hx hr1 hz hw, z, .inl rfl, w, .inl rfl, 1 - (1-r)⁻¹, ?_⟩
  have hr : 1-r ≠ 0 := sub_ne_zero.mpr hr1.symm
  calc
    x = (1-r)⁻¹ • ((1-r) • x) := (inv_smul_smul₀ hr _).symm
    _ = (1-r)⁻¹ • ((1-r) • x) + (1 - (1-r)⁻¹ * (1-r)) • z := by
      rw [inv_mul_cancel₀ hr, sub_self, zero_smul, add_zero]
    _ = _ := by unfold w; module

theorem seed [Infinite E] (h : HasRoom K E) (ext : CanExtend K E) :
    ∃ U V : Set E, U.Nontrivial ∧ V.Nontrivial ∧ Packing K U V ∧ (U ∪ V).Finite := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  have hfin : (({a} : Set E) ∪ {b}).Finite :=
    (Set.finite_singleton a).union (Set.finite_singleton b)
  have hsmall := hfin.lt_aleph0.trans_le (aleph0_le_mk E)
  have hp : Packing K ({a} : Set E) {b} := by
    refine ⟨by simpa using hab, ?_⟩
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ s t he
    simp only [Set.mem_singleton_iff] at ha₁ hb₁ ha₂ hb₂
    subst a₁ b₁ a₂ b₂
    refine ⟨?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    apply smul_left_injective K (sub_ne_zero.mpr hab)
    calc
      _ = (s • a + (1-s) • b) - b := by module
      _ = _ := by rw [he]; module
  obtain ⟨x, hx⟩ := h _ hsmall
  have hxc : ¬ Covers K ({a} : Set E) {b} x := by
    rintro ⟨a₁, ha₁, b₁, hb₁, t, he⟩
    simp only [Set.mem_singleton_iff] at ha₁ hb₁
    subst a₁ b₁
    exact hx a (.inl rfl) b (.inr rfl) b (.inr rfl) t (1-t) 0 (by ring) (by simpa using he)
  obtain ⟨c, d, hc, hd, hp', -⟩ := ext _ _ (Set.singleton_nonempty _)
    (Set.singleton_nonempty _) hp hsmall x hxc
  exact ⟨_, _, ⟨c, .inl rfl, a, .inr rfl, hc⟩, ⟨d, .inl rfl, b, .inr rfl, hd⟩,
    hp', ((Set.finite_singleton a).insert c).union ((Set.finite_singleton b).insert d)⟩

end AffineTiles
