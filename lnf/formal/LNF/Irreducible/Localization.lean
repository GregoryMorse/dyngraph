module

public import LNF.Reachability

public section

/-! Insertion and deletion localization (`cor:affected`, `cor:affecteddel`).

All statements are about the subtree-local return set `R_h(G) = LocalBody E (Anc h) h` for a
region predicate `P` (instantiated by `J.Anc h`), and the record set
`Records E P h w u` (the closed form of `lem:recid`).  Insertion/deletion is over the same
region predicate, i.e. over the same jungle. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

universe u
variable {V : Type u}

theorem reach_congr {E F : V → V → Prop} (h : ∀ a b, E a b ↔ F a b) {a b : V} :
    Reach E a b ↔ Reach F a b :=
  ⟨reach_mono (fun p q e => (h p q).mp e), reach_mono (fun p q e => (h p q).mpr e)⟩

theorem inside_insert_both {E : V → V → Prop} {P : V → Prop} {x y : V} (hx : P x) (hy : P y)
    (a b : V) : inside (insertEdge E x y) P a b ↔ insertEdge (inside E P) x y a b := by
  constructor
  · rintro ⟨pa, pb, e | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨pa, pb, e⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨pa, pb, e⟩ | ⟨rfl, rfl⟩)
    · exact ⟨pa, pb, Or.inl e⟩
    · exact ⟨hx, hy, Or.inr ⟨rfl, rfl⟩⟩

theorem inside_insert_not {E : V → V → Prop} {P : V → Prop} {x y : V} (h : ¬ (P x ∧ P y))
    (a b : V) : inside (insertEdge E x y) P a b ↔ inside E P a b := by
  constructor
  · rintro ⟨pa, pb, e | ⟨rfl, rfl⟩⟩
    · exact ⟨pa, pb, e⟩
    · exact absurd ⟨pa, pb⟩ h
  · rintro ⟨pa, pb, e⟩
    exact ⟨pa, pb, Or.inl e⟩

/-- If the inserted edge is not inside the region, or its target is not in the return set, the
return set is unchanged. -/
theorem insert_body_unchanged {E : V → V → Prop} {P : V → Prop} {x y h w : V}
    (cond : ¬ P x ∨ ¬ LocalBody E P h y) :
    LocalBody (insertEdge E x y) P h w ↔ LocalBody E P h w := by
  by_cases both : P x ∧ P y
  · have hy : ¬ LocalBody E P h y := by
      rcases cond with c | c
      · exact absurd both.1 c
      · exact c
    unfold LocalBody
    rw [reach_congr (inside_insert_both both.1 both.2)]
    constructor
    · rintro ⟨pw, r⟩
      refine ⟨pw, ?_⟩
      rcases reach_insert_cases r with r | ⟨_, r2⟩
      · exact r
      · exact absurd ⟨both.2, r2⟩ hy
    · rintro ⟨pw, r⟩
      exact ⟨pw, reach_mono (fun _ _ e => Or.inl e) r⟩
  · unfold LocalBody
    rw [reach_congr (inside_insert_not both)]

/-- Otherwise the return set grows exactly by the vertices reaching `x` inside the region. -/
theorem insert_body_changed {E : V → V → Prop} {P : V → Prop} {x y h w : V}
    (hx : P x) (hy : LocalBody E P h y) :
    LocalBody (insertEdge E x y) P h w ↔
      LocalBody E P h w ∨ (P w ∧ Reach (inside (insertEdge E x y) P) w x) := by
  unfold LocalBody at hy ⊢
  have pyx : P y := hy.1
  rw [reach_congr (inside_insert_both hx pyx)]
  constructor
  · rintro ⟨pw, r⟩
    rcases reach_insert_cases r with r | ⟨r1, _⟩
    · exact Or.inl ⟨pw, r⟩
    · exact Or.inr ⟨pw, (reach_congr (inside_insert_both hx pyx)).mpr r1⟩
  · rintro (⟨pw, r⟩ | ⟨pw, r⟩)
    · exact ⟨pw, reach_mono (fun _ _ e => Or.inl e) r⟩
    · refine ⟨pw, ?_⟩
      have r' := (reach_congr (inside_insert_both hx pyx)).mp r
      exact reach_trans (reach_trans r' (reach_edge (Or.inr ⟨rfl, rfl⟩)))
        (reach_mono (fun _ _ e => Or.inl e) hy.2)

/-- The closed form of the records at `h` (`lem:recid`): predecessors outside the region of the
transitive members other than `h`. -/
@[expose] def Records (E : V → V → Prop) (P : V → Prop) (h w u : V) : Prop :=
  LocalBody E P h u ∧ u ≠ h ∧ E w u ∧ ¬ P w

theorem records_insert_mono {E : V → V → Prop} {P : V → Prop} {x y h w u : V}
    (r : Records E P h w u) : Records (insertEdge E x y) P h w u :=
  ⟨localBody_mono (fun _ _ e => Or.inl e) r.1, r.2.1, Or.inl r.2.2.1, r.2.2.2⟩

/-- Record delta of an insertion at a header `h`: no record is removed; if the source lies
outside the region the only new record at an affected header is the pair `(x,y)`, and if it
lies inside the region the new records are the outside predecessors of the new members. -/
theorem records_insert_delta {E : V → V → Prop} {P : V → Prop} {x y h w u : V}
    (hy : LocalBody E P h y) (yh : y ≠ h) (outside : ¬ P x) :
    Records (insertEdge E x y) P h w u ↔ Records E P h w u ∨ (w = x ∧ u = y) := by
  have same : LocalBody (insertEdge E x y) P h u ↔ LocalBody E P h u :=
    insert_body_unchanged (Or.inl outside)
  constructor
  · rintro ⟨lb, une, e | ⟨rfl, rfl⟩, pw⟩
    · exact Or.inl ⟨same.mp lb, une, e, pw⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (r | ⟨rfl, rfl⟩)
    · exact records_insert_mono r
    · exact ⟨same.mpr hy, yh, Or.inr ⟨rfl, rfl⟩, outside⟩

theorem records_insert_delta_inside {E : V → V → Prop} {P : V → Prop} {x y h w u : V}
    (hx : P x) (hy : LocalBody E P h y) :
    Records (insertEdge E x y) P h w u ↔
      Records E P h w u ∨
        (LocalBody (insertEdge E x y) P h u ∧ ¬ LocalBody E P h u ∧ u ≠ h ∧
          insertEdge E x y w u ∧ ¬ P w) := by
  constructor
  · rintro ⟨lb, une, e, pw⟩
    by_cases old : LocalBody E P h u
    · rcases e with e | ⟨rfl, rfl⟩
      · exact Or.inl ⟨old, une, e, pw⟩
      · exact absurd hx pw
    · exact Or.inr ⟨lb, old, une, e, pw⟩
  · rintro (r | ⟨lb, _, une, e, pw⟩)
    · exact records_insert_mono r
    · exact ⟨lb, une, e, pw⟩

theorem records_insert_unchanged {E : V → V → Prop} {P : V → Prop} {x y h w u : V}
    (cond : ¬ LocalBody E P h y) :
    Records (insertEdge E x y) P h w u ↔ Records E P h w u := by
  have same : LocalBody (insertEdge E x y) P h u ↔ LocalBody E P h u :=
    insert_body_unchanged (Or.inr cond)
  constructor
  · rintro ⟨lb, une, e | ⟨rfl, rfl⟩, pw⟩
    · exact ⟨same.mp lb, une, e, pw⟩
    · exact absurd (same.mp lb) cond
  · exact records_insert_mono

/-- A new header can only be `y`, and only when the inserted source lies in `T(y)`. -/
theorem insert_new_header {E : V → V → Prop} {P : V → Prop} {x y h : V}
    (trivialBefore : ∀ w, LocalBody E P h w → w = h)
    (nontrivialAfter : ∃ w, w ≠ h ∧ LocalBody (insertEdge E x y) P h w)
    (hh : P h) : y = h ∧ P x := by
  have affected : P x ∧ LocalBody E P h y := by
    by_cases c : P x ∧ LocalBody E P h y
    · exact c
    · obtain ⟨w, wne, lb⟩ := nontrivialAfter
      have : ¬ P x ∨ ¬ LocalBody E P h y := by
        by_cases px : P x
        · exact Or.inr (fun l => c ⟨px, l⟩)
        · exact Or.inl px
      exact absurd ((insert_body_unchanged this).mp lb |> trivialBefore w) wne
  exact ⟨trivialBefore y affected.2, affected.1⟩

/-! Deletion. -/

theorem inside_remove {E : V → V → Prop} {P : V → Prop} {x y : V} (a b : V) :
    inside (removeEdge E x y) P a b ↔ removeEdge (inside E P) x y a b := by
  constructor
  · rintro ⟨pa, pb, e, n⟩
    exact ⟨⟨pa, pb, e⟩, n⟩
  · rintro ⟨⟨pa, pb, e⟩, n⟩
    exact ⟨pa, pb, e, n⟩

/-- A walk either avoids the deleted edge or splits at its first use. -/
theorem reach_remove_cases {F : V → V → Prop} {x y a b : V} (r : Reach F a b) :
    Reach (removeEdge F x y) a b ∨
      (F x y ∧ Reach (removeEdge F x y) a x ∧ Reach F y b) := by
  induction r with
  | refl => exact Or.inl Reach.refl
  | @tail p q _ e ih =>
    by_cases same : p = x ∧ q = y
    · obtain ⟨rfl, rfl⟩ := same
      rcases ih with i | ⟨_, i, _⟩
      · exact Or.inr ⟨e, i, Reach.refl⟩
      · exact Or.inr ⟨e, i, Reach.refl⟩
    · rcases ih with i | ⟨hF, i, j⟩
      · exact Or.inl (Reach.tail i ⟨e, same⟩)
      · exact Or.inr ⟨hF, i, Reach.tail j e⟩

theorem localBody_remove_mono {E : V → V → Prop} {P : V → Prop} {x y h w : V} :
    LocalBody (removeEdge E x y) P h w → LocalBody E P h w :=
  fun m => localBody_mono (fun _ _ e => e.1) m

/-- Deletion: an unaffected stage keeps its return set. -/
theorem delete_body_unchanged {E : V → V → Prop} {P : V → Prop} {x y h w : V}
    (cond : ¬ P x ∨ ¬ LocalBody E P h y) :
    LocalBody (removeEdge E x y) P h w ↔ LocalBody E P h w := by
  refine ⟨localBody_remove_mono, ?_⟩
  rintro ⟨pw, r⟩
  refine ⟨pw, (reach_congr inside_remove).mpr ?_⟩
  rcases reach_remove_cases r with r | ⟨⟨px, py, _⟩, _, r2⟩
  · exact r
  · rcases cond with c | c
    · exact absurd px c
    · exact absurd ⟨py, r2⟩ c

/-- Deletion: leavers lie in the backward cone of `x` inside the region, and everything else
stays. -/
theorem delete_body_leavers {E : V → V → Prop} {P : V → Prop} {x y h w : V}
    (inBody : LocalBody E P h w)
    (notLeaver : ¬ (P w ∧ Reach (inside (removeEdge E x y) P) w x)) :
    LocalBody (removeEdge E x y) P h w := by
  obtain ⟨pw, r⟩ := inBody
  refine ⟨pw, (reach_congr inside_remove).mpr ?_⟩
  rcases reach_remove_cases r with r | ⟨_, r1, _⟩
  · exact r
  · exact absurd ⟨pw, (reach_congr inside_remove).mpr r1⟩ notLeaver

/-- Records after a deletion are a subset: records are only removed. -/
theorem records_remove_mono {E : V → V → Prop} {P : V → Prop} {x y h w u : V}
    (r : Records (removeEdge E x y) P h w u) : Records E P h w u :=
  ⟨localBody_remove_mono r.1, r.2.1, r.2.2.1.1, r.2.2.2⟩

/-- Deleting an edge whose target is outside the return set changes no record except that the
pair `(x,y)` disappears when its source is outside the region. -/
theorem records_remove_outside {E : V → V → Prop} {P : V → Prop} {x y h w u : V}
    (hy : LocalBody E P h y) (yh : y ≠ h) (outside : ¬ P x) :
    Records (removeEdge E x y) P h w u ↔ Records E P h w u ∧ ¬ (w = x ∧ u = y) := by
  have same : LocalBody (removeEdge E x y) P h u ↔ LocalBody E P h u :=
    delete_body_unchanged (Or.inl outside)
  constructor
  · intro r
    exact ⟨records_remove_mono r, r.2.2.1.2⟩
  · rintro ⟨⟨lb, une, e, pw⟩, n⟩
    exact ⟨same.mpr lb, une, ⟨e, n⟩, pw⟩

/-- An affected stage with the source inside the region loses exactly the records of its
leavers. -/
theorem records_remove_inside {E : V → V → Prop} {P : V → Prop} {x y h w u : V}
    (hx : P x) :
    (Records E P h w u ∧ ¬ Records (removeEdge E x y) P h w u) ↔
      (Records E P h w u ∧ ¬ LocalBody (removeEdge E x y) P h u) := by
  constructor
  · rintro ⟨r, n⟩
    refine ⟨r, fun lb => n ⟨lb, r.2.1, ⟨r.2.2.1, ?_⟩, r.2.2.2⟩⟩
    rintro ⟨rfl, rfl⟩
    exact r.2.2.2 hx
  · rintro ⟨r, n⟩
    exact ⟨r, fun r' => n r'.1⟩

theorem records_remove_unchanged {E : V → V → Prop} {P : V → Prop} {x y h w u : V}
    (cond : ¬ LocalBody E P h y) :
    Records (removeEdge E x y) P h w u ↔ Records E P h w u := by
  have same : LocalBody (removeEdge E x y) P h u ↔ LocalBody E P h u :=
    delete_body_unchanged (Or.inr cond)
  constructor
  · exact records_remove_mono
  · rintro ⟨lb, une, e, pw⟩
    refine ⟨same.mpr lb, une, ⟨e, ?_⟩, pw⟩
    rintro ⟨rfl, rfl⟩
    exact cond lb

/-- A non-trivial return set exists iff there is a non-self back edge into `h`
(for a region containing `h`). -/
theorem nontrivial_iff_back {E : V → V → Prop} {P : V → Prop} {h : V} (hh : P h) :
    (∃ u, u ≠ h ∧ LocalBody E P h u) ↔ ∃ v, v ≠ h ∧ P v ∧ E v h := by
  constructor
  · rintro ⟨u, une, pu, r⟩
    have claim : ∀ q, Reach (inside E P) u q → q = h → ∃ v, v ≠ h ∧ P v ∧ E v h := by
      intro q rr
      induction rr with
      | refl => intro e; exact absurd e une
      | @tail p c _ e ih =>
        intro ec
        by_cases ph : p = h
        · exact ih ph
        · exact ⟨p, ph, e.1, by rw [← ec]; exact e.2.2⟩
    exact claim h r rfl
  · rintro ⟨v, vne, pv, e⟩
    exact ⟨v, vne, pv, Reach.tail Reach.refl ⟨pv, hh, e⟩⟩

/-- A header dissolves under deletion exactly when the deleted edge was the last non-self back
edge into it, which forces `h = y`. -/
theorem delete_dissolve {E : V → V → Prop} {P : V → Prop} {x y h : V} (hh : P h) :
    ((∃ u, u ≠ h ∧ LocalBody E P h u) ∧ (∀ u, LocalBody (removeEdge E x y) P h u → u = h)) ↔
      (y = h ∧ x ≠ h ∧ P x ∧ E x h ∧
        ∀ v, v ≠ h → P v → ¬ removeEdge E x y v h) := by
  constructor
  · rintro ⟨hn, ht⟩
    obtain ⟨v, vne, pv, e⟩ := (nontrivial_iff_back hh).mp hn
    have none : ∀ v, v ≠ h → P v → ¬ removeEdge E x y v h := by
      intro v vne pv e'
      exact vne (ht v (((nontrivial_iff_back (E := removeEdge E x y) hh).mpr ⟨v, vne, pv, e'⟩).elim
        (fun u hu => absurd (ht u hu.2) hu.1)))
    have gone : ¬ removeEdge E x y v h := none v vne pv
    have vx : v = x ∧ h = y := by
      by_cases same : v = x ∧ h = y
      · exact same
      · exact absurd ⟨e, same⟩ gone
    obtain ⟨rfl, rfl⟩ := vx
    exact ⟨rfl, vne, pv, e, none⟩
  · rintro ⟨rfl, xne, px, e, none⟩
    refine ⟨(nontrivial_iff_back hh).mpr ⟨x, xne, px, e⟩, ?_⟩
    intro u hu
    apply Classical.byContradiction
    intro une
    exact (nontrivial_iff_back (E := removeEdge E x y) hh).mp ⟨u, une, hu⟩ |>.elim
      fun v hv => none v hv.1 hv.2.1 hv.2.2

end LNF.Irreducible
