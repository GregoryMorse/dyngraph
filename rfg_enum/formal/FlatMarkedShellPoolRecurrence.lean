module
public import FlatMarkedShellNativeProduct

@[expose] public section

/-! The literal permitted pool propagates by adjoining exactly the limbo. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

theorem flat_marked_shell_portal_reach_partition {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (v : Sum C (Sum L P))
    (path : Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) (.inl portal) v) :
    (∃ c, v = .inl c) ∨
      (∃ p, v = .inr (.inr p) ∧ Reach (deleteVertex data.core.val entry) focus p) := by
  induction path with
  | refl => exact Or.inl ⟨portal, rfl⟩
  | @tail a b before edge ih =>
    rcases ih with ⟨c, rfl⟩ | ⟨p, rfl, reached⟩
    · rcases b with d | (l | q)
      · exact Or.inl ⟨d, rfl⟩
      · exact False.elim edge.2.2
      · exact Or.inr ⟨q, rfl, edge.2.2.1.symm ▸ Reach.refl⟩
    · rcases b with d | (l | q)
      · rcases data.portalSupported p edge.2.2.2 with same | absent
        · exact False.elim (edge.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same))
        · exact False.elim (absent reached)
      · rcases data.limboSupported p l edge.2.2 with same | absent
        · exact False.elim (edge.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same))
        · exact False.elim (absent reached)
      · exact Or.inr ⟨q, rfl, .tail reached
          ⟨fun same => edge.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same),
           fun same => edge.2.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same), edge.2.2⟩⟩

theorem flat_marked_shell_portal_reaches_cone (cones : FiniteListing C)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) (c : C) :
    Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) (.inl portal) (.inl c) := by
  obtain ⟨s, source, path⟩ := dag_source_reaches cones data.cone.fst.val.property c
  have same := (data.cone.fst.property s).mp source
  subst s
  exact reach_map (fun c : C => (Sum.inl c : Sum C (Sum L P)))
    (fun _ _ edge => ⟨(by intro same; cases same), (by intro same; cases same), edge⟩) path

theorem flat_marked_shell_portal_core_reach_iff (cones : FiniteListing C)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (p : P) (different : p ≠ entry) :
    Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) (.inl portal) (.inr (.inr p)) ↔
      Reach (deleteVertex data.core.val entry) focus p := by
  constructor
  · intro path
    rcases flat_marked_shell_portal_reach_partition data _ path with ⟨c, same⟩ | ⟨q, same, reached⟩
    · cases same
    · have equal : p = q := Sum.inr.inj (Sum.inr.inj same)
      exact equal.symm ▸ reached
  · intro reached
    have focusDifferent : focus ≠ entry := by
      intro same
      have atEntry : Reach (deleteVertex data.core.val entry) entry p := same ▸ reached
      exact different (deleted_sink_reach_eq (fun q edge => edge.1 rfl) atEntry)
    obtain ⟨sink, atSink, _⟩ := dag_reaches_sink cones data.cone.fst.val.property portal
    have prefixPath := flat_marked_shell_portal_reaches_cone cones data sink
    have shot : deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))
        (.inl sink) (.inr (.inr focus)) :=
      ⟨(by intro same; cases same), fun same => focusDifferent (Sum.inr.inj (Sum.inr.inj same)),
        rfl, data.cone.snd.property sink atSink⟩
    exact reach_trans (.tail prefixPath shot) ((flat_marked_shell_focus_core_reach_iff data p).mpr reached)

theorem flat_marked_shell_permitted_pool_step (cones : FiniteListing C)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (v : Sum C (Sum L P)) :
    (v = .inr (.inr entry) ∨
      ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) (.inl portal) v) ↔
    (∃ l, v = .inr (.inl l)) ∨
      (∃ p, v = .inr (.inr p) ∧ (p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p)) := by
  classical
  rcases v with c | (l | p)
  · constructor
    · rintro (same | absent)
      · cases same
      · exact False.elim (absent (flat_marked_shell_portal_reaches_cone cones data c))
    · rintro (⟨l, same⟩ | ⟨p, same, _⟩) <;> cases same
  · constructor
    · intro _; exact Or.inl ⟨l, rfl⟩
    · intro _
      right
      intro path
      rcases flat_marked_shell_portal_reach_partition data _ path with ⟨c, same⟩ | ⟨p, same, _⟩ <;> cases same
  · constructor
    · intro member
      refine Or.inr ⟨p, rfl, ?_⟩
      rcases member with same | absent
      · exact Or.inl (Sum.inr.inj (Sum.inr.inj same))
      · by_cases same : p = entry
        · exact Or.inl same
        · exact Or.inr (fun reached => absent ((flat_marked_shell_portal_core_reach_iff cones data p same).mpr reached))
    · rintro (⟨l, same⟩ | ⟨q, same, allowed⟩)
      · cases same
      · have equal : p = q := Sum.inr.inj (Sum.inr.inj same)
        subst q
        rcases allowed with same | absent
        · exact Or.inl (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same)
        · by_cases same : p = entry
          · exact Or.inl (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same)
          · exact Or.inr (fun path => absent ((flat_marked_shell_portal_core_reach_iff cones data p same).mp path))

noncomputable def flatMarkedShellRecursivePoolLabels (cones : FiniteListing C)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :
    LabelIso (Sum L (FlatMarkedCorePool data.core focus))
      {v : Sum C (Sum L P) // v = .inr (.inr entry) ∨
        ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) (.inl portal) v} := by
  let S : Sum C (Sum L P) → Prop := fun v => v = .inr (.inr entry) ∨
    ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) (.inl portal) v
  let forward : Sum L (FlatMarkedCorePool data.core focus) → {v // S v} := fun w =>
    match w with
    | .inl l => ⟨.inr (.inl l), (flat_marked_shell_permitted_pool_step cones data _).mpr (Or.inl ⟨l, rfl⟩)⟩
    | .inr p => ⟨.inr (.inr p.val), (flat_marked_shell_permitted_pool_step cones data _).mpr
        (Or.inr ⟨p.val, rfl, p.property⟩)⟩
  let backward : {v // S v} → Sum L (FlatMarkedCorePool data.core focus) := fun v => by
    rcases v with ⟨v, member⟩
    rcases v with c | (l | p)
    · exact False.elim (by
        rcases (flat_marked_shell_permitted_pool_step cones data _).mp member with ⟨l, same⟩ | ⟨p, same, _⟩ <;> cases same)
    · exact .inl l
    · have allowed : p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p := by
        rcases (flat_marked_shell_permitted_pool_step cones data _).mp member with ⟨l, same⟩ | ⟨q, same, allowed⟩
        · cases same
        · have equal : p = q := Sum.inr.inj (Sum.inr.inj same)
          exact equal.symm ▸ allowed
      exact .inr ⟨p, allowed⟩
  refine ⟨forward, backward, ?_, ?_⟩
  · intro w
    rcases w with l | p <;> rfl
  · intro v
    apply Subtype.ext
    rcases v with ⟨v, member⟩
    rcases v with c | (l | p)
    · rcases (flat_marked_shell_permitted_pool_step cones data _).mp member with ⟨l, same⟩ | ⟨p, same, _⟩ <;> cases same
    · rfl
    · rfl

theorem flat_marked_shell_permitted_pool_size_step (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :
    (subtypeListing (sumListing cones (sumListing limbos cores)) (fun v =>
      v = .inr (.inr entry) ∨
      ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) (.inl portal) v)).elements.length =
    limbos.elements.length +
      (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p)).elements.length := by
  let pool := subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p)
  let labels := flatMarkedShellRecursivePoolLabels cones data
  have size := (bijection_listing_length (sumListing limbos pool)
    (subtypeListing (sumListing cones (sumListing limbos cores)) (fun v =>
      v = .inr (.inr entry) ∨
      ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) (.inl portal) v))
    labels.forward labels.backward
    labels.left_inverse labels.right_inverse).symm
  simpa only [sumListing, List.length_append, List.length_map] using size

theorem flat_marked_terminal_core_pool_size (cores : FiniteListing P) {entry : P}
    (core : FlatStrongGraph P entry) :
    (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) entry p)).elements.length =
      cores.elements.length := by
  have allowed : ∀ p : P, p = entry ∨ ¬ Reach (deleteVertex core.val entry) entry p := by
    intro p
    classical
    by_cases same : p = entry
    · exact Or.inl same
    · exact Or.inr (fun path => same (deleted_sink_reach_eq (fun q edge => edge.1 rfl) path))
  exact bijection_listing_length _ cores (fun p => p.val) (fun p => ⟨p, allowed p⟩)
    (fun _ => rfl) (fun _ => rfl)

end ReducibleFlow.Formal

