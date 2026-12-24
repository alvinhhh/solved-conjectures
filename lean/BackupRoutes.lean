import BackupFrame

/-! Two-move threats against the targets of a frame. A target point has only
road midpoints and its own lines as neighbours, so a threat from a vertex is
read off from the kind of that vertex. -/
namespace Backup.Board
open Node Finset
open scoped Classical

section
variable {k : ℕ} {P L : Type} {B : Board k P L}

private theorem near_split {x y : B.Node} (h : Near B.graph x y) :
    x = y ∨ B.Edge x y ∨ B.Edge y x := h

variable (B) in
private theorem pt_inj : Function.Injective (Node.pt : P → B.Node) := by
  intro a b h
  cases h
  rfl

private theorem pt_pt {u w : P} (h : Near B.graph (.pt u) (.pt w)) : u = w := by
  rcases near_split h with h | h | h
  · cases h
    rfl
  · cases h
  · cases h

private theorem pt_ln {u : P} {b : L} (h : Near B.graph (.pt u) (.ln b)) :
    ∃ j, b = B.line u j := by
  rcases near_split h with h | h | h
  · cases h
  · cases h with
    | inc _ j => exact ⟨j, rfl⟩
  · cases h

private theorem pt_mid {u : P} {e : B.Road} (h : Near B.graph (.pt u) (.mid e)) :
    u = e.val.1 ∨ u = e.val.2.2 := by
  rcases near_split h with h | h | h
  · cases h
  · cases h
  · cases h with
    | roadL _ => exact Or.inl rfl
    | roadR _ => exact Or.inr rfl

private theorem ln_ln {a b : L} (h : Near B.graph (.ln a) (.ln b)) : a = b ∨ B.cross a b := by
  rcases near_split h with h | h | h
  · cases h
    exact Or.inl rfl
  · cases h with
    | direct g => exact Or.inr g
  · cases h with
    | direct g => exact Or.inr (B.flip g)

private theorem ln_mid {a : L} {e : B.Road} (h : Near B.graph (.ln a) (.mid e)) : False := by
  rcases near_split h with h | h | h <;> cases h

private theorem mid_mid {e f : B.Road} (h : Near B.graph (.mid e) (.mid f)) : e = f := by
  rcases near_split h with h | h | h
  · cases h
    rfl
  · cases h
  · cases h

private theorem guard_pt {a : L} {w : P} (h : Near B.graph (.guard a) (.pt w)) : False := by
  rcases near_split h with h | h | h <;> cases h

private theorem guard_ln {a b : L} (h : Near B.graph (.guard a) (.ln b)) : B.cross a b := by
  rcases near_split h with h | h | h
  · cases h
  · cases h with
    | cover _ g => exact g
  · cases h

private theorem guard_mid {a : L} {e : B.Road} (h : Near B.graph (.guard a) (.mid e)) :
    False := by
  rcases near_split h with h | h | h <;> cases h

private theorem hub_pt {w : P} (h : Near B.graph .hub (.pt w)) : False := by
  rcases near_split h with h | h | h <;> cases h

private theorem hub_ln {b : L} (h : Near B.graph .hub (.ln b)) : False := by
  rcases near_split h with h | h | h <;> cases h

private theorem hub_mid {e : B.Road} (h : Near B.graph .hub (.mid e)) : False := by
  rcases near_split h with h | h | h <;> cases h

private theorem post_pt {a : L} {w : P} (h : Near B.graph (.post a) (.pt w)) : False := by
  rcases near_split h with h | h | h <;> cases h

private theorem post_ln {a b : L} (h : Near B.graph (.post a) (.ln b)) : a = b := by
  rcases near_split h with h | h | h
  · cases h
  · cases h
    rfl
  · cases h

private theorem post_mid {a : L} {e : B.Road} (h : Near B.graph (.post a) (.mid e)) :
    False := by
  rcases near_split h with h | h | h <;> cases h

private theorem link_pt {f : B.Gate} {w : P} (h : Near B.graph (.link f) (.pt w)) : False := by
  rcases near_split h with h | h | h <;> cases h

private theorem link_ln {f : B.Gate} {b : L} (h : Near B.graph (.link f) (.ln b)) :
    f.val.2 = b := by
  rcases near_split h with h | h | h
  · cases h
  · cases h
    rfl
  · cases h

private theorem link_mid {f : B.Gate} {e : B.Road} (h : Near B.graph (.link f) (.mid e)) :
    False := by
  rcases near_split h with h | h | h <;> cases h

private theorem arch_pt {f : B.Arch} {w : P} (h : Near B.graph (.arch f) (.pt w)) : False := by
  rcases near_split h with h | h | h <;> cases h

private theorem arch_ln {f : B.Arch} {b : L} (h : Near B.graph (.arch f) (.ln b)) :
    f.val.1 = b ∨ f.val.2 = b := by
  rcases near_split h with h | h | h
  · cases h
  · cases h with
    | archL _ => exact Or.inl rfl
    | archR _ => exact Or.inr rfl
  · cases h

private theorem arch_mid {f : B.Arch} {e : B.Road} (h : Near B.graph (.arch f) (.mid e)) :
    False := by
  rcases near_split h with h | h | h <;> cases h

/-- The middle vertex of a threat against a point is that point, one of its
lines, or the midpoint of a road ending there. -/
private theorem threat_split {x : B.Node} {w : P} (h : Threat B.graph x (.pt w)) :
    Near B.graph x (.pt w) ∨ (∃ j, Near B.graph x (.ln (B.line w j))) ∨
      ∃ e : B.Road, (e.val.1 = w ∨ e.val.2.2 = w) ∧ Near B.graph x (.mid e) := by
  obtain ⟨m, h1, h2⟩ := h
  rcases near_split h2 with h2 | h2 | h2
  · subst h2
    exact Or.inl h1
  · cases h2 with
    | roadL e => exact Or.inr (Or.inr ⟨e, Or.inl rfl, h1⟩)
    | roadR e => exact Or.inr (Or.inr ⟨e, Or.inr rfl, h1⟩)
  · cases h2 with
    | inc _ j => exact Or.inr (Or.inl ⟨j, h1⟩)

private theorem threat_branch {v w : P} {i : Fin k} (h : B.branch v i w) :
    Threat B.graph (.pt v) (.pt w) :=
  ⟨.mid ⟨(v, i, w), h⟩, (Edge.roadL (B := B) ⟨(v, i, w), h⟩).back,
    (Edge.roadR (B := B) ⟨(v, i, w), h⟩).near⟩

private theorem threat_pt {u w : P} (h : Threat B.graph (.pt u) (.pt w)) :
    B.LocalPoint u w := by
  rcases threat_split h with hn | ⟨j, hn⟩ | ⟨e, he, hn⟩
  · exact Or.inl (pt_pt hn)
  · obtain ⟨l, hl⟩ := pt_ln hn
    have hc : j = l := (B.hue w j).symm.trans ((congrArg B.color hl).trans (B.hue u l))
    subst hc
    exact Or.inr (Or.inl ⟨_, hl.symm⟩)
  · clear h
    rcases he with rfl | rfl
    · rcases pt_mid hn with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨e.val.2.1, B.reverse e.property⟩)
    · rcases pt_mid hn with rfl | rfl
      · exact Or.inr (Or.inr ⟨e.val.2.1, e.property⟩)
      · exact Or.inl rfl

private theorem threat_ln {a : L} {w : P} (h : Threat B.graph (.ln a) (.pt w)) :
    B.LocalLine a w := by
  rcases threat_split h with h | ⟨j, h⟩ | ⟨_, -, h⟩
  · exact Or.inl (pt_ln h.symm)
  · rcases ln_ln h with g | g
    · exact Or.inl ⟨j, g⟩
    · exact Or.inr ⟨j, g⟩
  · exact (ln_mid h).elim

private theorem threat_guard {a : L} {w : P} (h : Threat B.graph (.guard a) (.pt w)) :
    B.LocalLine a w := by
  rcases threat_split h with h | ⟨j, h⟩ | ⟨_, -, h⟩
  · exact (guard_pt h).elim
  · exact Or.inr ⟨j, guard_ln h⟩
  · exact (guard_mid h).elim

private theorem threat_mid {e : B.Road} {w : P} (h : Threat B.graph (.mid e) (.pt w)) :
    w = e.val.1 ∨ w = e.val.2.2 := by
  rcases threat_split h with h | ⟨_, h⟩ | ⟨f, hf, h⟩
  · exact pt_mid h.symm
  · exact (ln_mid h.symm).elim
  · have hef : e = f := mid_mid h
    subst hef
    exact hf.imp Eq.symm Eq.symm

private theorem threat_hub {w : P} (h : Threat B.graph .hub (.pt w)) : False := by
  rcases threat_split h with h | ⟨_, h⟩ | ⟨_, -, h⟩
  · exact hub_pt h
  · exact hub_ln h
  · exact hub_mid h

private theorem threat_post {a : L} {w : P} (h : Threat B.graph (.post a) (.pt w)) :
    B.Beside a w := by
  rcases threat_split h with h | ⟨j, h⟩ | ⟨_, -, h⟩
  · exact (post_pt h).elim
  · exact ⟨j, post_ln h⟩
  · exact (post_mid h).elim

private theorem threat_link {f : B.Gate} {w : P} (h : Threat B.graph (.link f) (.pt w)) :
    B.Beside f.val.2 w := by
  rcases threat_split h with h | ⟨j, h⟩ | ⟨_, -, h⟩
  · exact (link_pt h).elim
  · exact ⟨j, link_ln h⟩
  · exact (link_mid h).elim

private theorem threat_arch {f : B.Arch} {w : P} (h : Threat B.graph (.arch f) (.pt w)) :
    B.Beside f.val.1 w ∨ B.Beside f.val.2 w := by
  rcases threat_split h with h | ⟨j, h⟩ | ⟨_, -, h⟩
  · exact (arch_pt h).elim
  · rcases arch_ln h with g | g
    · exact Or.inl ⟨j, g⟩
    · exact Or.inr ⟨j, g⟩
  · exact (arch_mid h).elim

/-- A bound on threatened target points transfers to their vertices. -/
private theorem bound_of {T : Finset P} {x : B.Node} (A : Finset P) (hA : A.card ≤ 2)
    (h : ∀ w ∈ T, Threat B.graph x (.pt w) → w ∈ A) :
    ∃ C : Finset B.Node, C.card ≤ 2 ∧
      ∀ w ∈ T.image (Node.pt : P → B.Node), Threat B.graph x w → w ∈ C :=
  ⟨A.image Node.pt, Finset.card_image_le.trans hA, fun w hw ht => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image_of_mem _ (h u hu ht)⟩

/-- At most one target lies on a given line. -/
private theorem beside_pick [Fintype P] (D : B.Frame) (v : P) (i : Fin k) (a : L) :
    ∃ A : Finset P, A.card ≤ 1 ∧ ∀ w ∈ D.targets v i, B.Beside a w → w ∈ A :=
  ⟨(D.targets v i).filter (fun w => B.Beside a w),
    Finset.card_le_one.mpr (fun w hw u hu =>
      D.sparse v i a w (Finset.mem_filter.mp hw).1 u (Finset.mem_filter.mp hu).1
        (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hu).2),
    fun _ hw h => Finset.mem_filter.mpr ⟨hw, h⟩⟩

end

/-- The targets of a frame give the routes required by a shelter. -/
theorem Frame.routes {k : ℕ} {P L : Type} [Fintype P] {B : Board k P L} (D : B.Frame) (v : P) (i : Fin k) :
    ∃ F : Finset B.Node, 4*k ≤ F.card ∧ F ⊆ univ.image Node.pt ∧
      (∀ w ∈ F, Threat B.graph (.pt v) w) ∧
      (∀ x : B.Node, x ≠ .pt v →
        (B.Zone v i x → Near B.graph x (.ln (B.line v i)) ∧ x ≠ .ln (B.line v i)) →
        ∃ A : Finset B.Node, A.card ≤ 2 ∧ ∀ w ∈ F, Threat B.graph x w → w ∈ A) := by
  refine ⟨(D.targets v i).image Node.pt, ?_,
    Finset.image_subset_image (Finset.subset_univ _), ?_, ?_⟩
  · exact Nat.le_of_eq
      ((Finset.card_image_of_injective _ (pt_inj B)).trans (D.count v i)).symm
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact threat_branch (D.step v i u hu)
  · intro x hx hz
    cases x with
    | pt u =>
      obtain ⟨A, hA, h⟩ := D.point v i u (fun g => hx (congrArg Node.pt g))
      exact bound_of A hA (fun w hw ht => h w hw (threat_pt ht))
    | ln a =>
      have ha : a ≠ B.line v i := by
        intro g
        have hn : Near B.graph (.ln a) (.ln (B.line v i)) := Or.inl (congrArg Node.ln g)
        have hzone : B.Zone v i (.ln a) := Or.inl ⟨hx, hn⟩
        exact (hz hzone).2 (congrArg Node.ln g)
      obtain ⟨A, hA, h⟩ := D.lines v i a ha
      exact bound_of A hA (fun w hw ht => h w hw (threat_ln ht))
    | hub =>
      exact bound_of ∅ (by simp) (fun _ _ ht => (threat_hub ht).elim)
    | mid e =>
      exact bound_of {e.val.1, e.val.2.2} Finset.card_le_two (fun _ _ ht =>
        Finset.mem_insert.mpr ((threat_mid ht).imp id (fun g => Finset.mem_singleton.mpr g)))
    | post a =>
      obtain ⟨A, hA, h⟩ := beside_pick D v i a
      exact bound_of A (by omega) (fun w hw ht => h w hw (threat_post ht))
    | arch f =>
      obtain ⟨A1, hA1, h1⟩ := beside_pick D v i f.val.1
      obtain ⟨A2, hA2, h2⟩ := beside_pick D v i f.val.2
      have hc := Finset.card_union_le A1 A2
      refine bound_of (A1 ∪ A2) (by omega) (fun w hw ht => ?_)
      rcases threat_arch ht with g | g
      · exact Finset.mem_union_left _ (h1 w hw g)
      · exact Finset.mem_union_right _ (h2 w hw g)
    | guard a =>
      have ha : a ≠ B.line v i := by
        intro g
        have hzone : B.Zone v i (.guard a) := Or.inr (congrArg Node.guard g)
        exact B.opposite (guard_ln (hz hzone).1) (congrArg B.sign g)
      obtain ⟨A, hA, h⟩ := D.lines v i a ha
      exact bound_of A hA (fun w hw ht => h w hw (threat_guard ht))
    | link f =>
      obtain ⟨A, hA, h⟩ := beside_pick D v i f.val.2
      exact bound_of A (by omega) (fun w hw ht => h w hw (threat_link ht))

end Backup.Board

#print axioms Backup.Board.Frame.routes
