module
public import FlatMarkedShellFocusValidity

@[expose] public section

/-! The independent shell recovers its actual canonical physical regions. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

theorem flat_marked_shell_deleted_core_cannot_reach_cone {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (p : P) (v : Sum C (Sum L P))
    (path : Reach (deleteVertex (flatMarkedShellRelation data) (.inl portal)) (.inr (.inr p)) v) :
    ∀ c, v ≠ .inl c := by
  induction path with
  | refl => intro c same; cases same
  | @tail a b path edge ih =>
    intro c same
    subst b
    rcases a with a | (a | a)
    · exact ih a rfl
    · exact edge.2.1 (congrArg Sum.inl edge.2.2.1)
    · exact edge.2.1 (congrArg Sum.inl edge.2.2.1)

theorem flat_marked_shell_deleted_limbo_stays_limbo {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (l : L) (v : Sum C (Sum L P))
    (path : Reach (deleteVertex (flatMarkedShellRelation data) (.inl portal)) (.inr (.inl l)) v) :
    ∃ k, v = .inr (.inl k) := by
  induction path with
  | refl => exact ⟨l, rfl⟩
  | @tail a b path edge ih =>
    obtain ⟨k, rfl⟩ := ih
    rcases b with c | (m | p)
    · exact False.elim (edge.2.1 (congrArg Sum.inl edge.2.2.1))
    · exact ⟨m, rfl⟩
    · exact False.elim edge.2.2

theorem flat_marked_shell_deleted_core_paths {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (p q : P) :
    Reach (deleteVertex (flatMarkedShellRelation data) (.inl portal)) (.inr (.inr p)) (.inr (.inr q)) := by
  exact reach_map (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P)))
    (fun _ _ edge => ⟨(by intro same; cases same), (by intro same; cases same), edge⟩)
    (data.core.property.1 p q)

theorem flat_marked_shell_core_region_recovery {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (v : Sum C (Sum L P)) :
    DeletedSCC (flatMarkedShellRelation data) (.inl portal) (.inr (.inr entry)) v ↔
      ∃ p, v = .inr (.inr p) := by
  constructor
  · intro member
    rcases v with c | (l | p)
    · exact False.elim (flat_marked_shell_deleted_core_cannot_reach_cone data entry _ member.2.1 c rfl)
    · obtain ⟨k, same⟩ := flat_marked_shell_deleted_limbo_stays_limbo data l _ member.2.2
      cases same
    · exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(by intro same; cases same), flat_marked_shell_deleted_core_paths data entry p,
      flat_marked_shell_deleted_core_paths data p entry⟩

theorem flat_marked_shell_deleted_entry_reaches_limbo (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) (l : L) :
    Reach (deleteVertex (flatMarkedShellRelation data) (.inl portal)) (.inr (.inr entry)) (.inr (.inl l)) := by
  obtain ⟨s, source, path⟩ := dag_source_reaches limbos data.limbo.fst.property l
  obtain ⟨p, edge⟩ := data.limbo.snd.snd.property s source
  have feed : Reach (deleteVertex (flatMarkedShellRelation data) (.inl portal))
      (.inr (.inr entry)) (.inr (.inl s)) :=
    .tail (flat_marked_shell_deleted_core_paths data entry p)
      ⟨(by intro same; cases same), (by intro same; cases same), edge⟩
  have drain : Reach (deleteVertex (flatMarkedShellRelation data) (.inl portal))
      (.inr (.inl s)) (.inr (.inl l)) :=
    reach_map (fun l : L => (Sum.inr (Sum.inl l) : Sum C (Sum L P)))
      (fun _ _ edge => ⟨(by intro same; cases same), (by intro same; cases same), edge⟩) path
  exact reach_trans feed drain

theorem flat_marked_shell_cone_region_recovery (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (v : Sum C (Sum L P)) :
    DominatorCone (flatMarkedShellRelation data) (.inr (.inr entry)) (.inl portal) v ↔
      ∃ c, v = .inl c := by
  constructor
  · intro member
    rcases v with c | (l | p)
    · exact ⟨c, rfl⟩
    · exact False.elim (deleted_reachable_outside_cone (by intro same; cases same)
        (by intro same; cases same) (flat_marked_shell_deleted_entry_reaches_limbo limbos data l) member)
    · exact False.elim (deleted_reachable_outside_cone (by intro same; cases same)
        (by intro same; cases same) (flat_marked_shell_deleted_core_paths data entry p) member)
  · rintro ⟨c, rfl⟩
    exact Or.inr (Or.inr (fun path => flat_marked_shell_deleted_core_cannot_reach_cone data entry _ path c rfl))

theorem flat_marked_shell_limbo_region_recovery (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (v : Sum C (Sum L P)) :
    FlatMarkedLimboRegion (flatMarkedShellRelation data) (.inr (.inr entry)) (.inl portal) v ↔
      ∃ l, v = .inr (.inl l) := by
  rw [FlatMarkedLimboRegion, flat_marked_shell_cone_region_recovery limbos data,
    flat_marked_shell_core_region_recovery data]
  rcases v with c | (l | p)
  · constructor
    · intro member; exact False.elim (member.1 ⟨c, rfl⟩)
    · rintro ⟨l, same⟩; cases same
  · constructor
    · intro _; exact ⟨l, rfl⟩
    · intro _; constructor <;> rintro ⟨_, same⟩ <;> cases same
  · constructor
    · intro member; exact False.elim (member.2 ⟨p, rfl⟩)
    · rintro ⟨l, same⟩; cases same

theorem flat_marked_shell_actual_focus (cones : FiniteListing C) (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :
    ConeFocus (flatMarkedShellRelation data) (.inr (.inr entry)) (.inl portal) (.inr (.inr focus)) := by
  have outside : ¬ DominatorCone (flatMarkedShellRelation data) (.inr (.inr entry))
      (.inl portal) (.inr (.inr focus)) := by
    rw [flat_marked_shell_cone_region_recovery limbos data]
    rintro ⟨c, same⟩; cases same
  refine ⟨(by intro same; cases same), outside, ?_, ?_⟩
  · obtain ⟨s, sink, _⟩ := dag_reaches_sink cones data.cone.fst.val.property portal
    exact ⟨.inl s, (flat_marked_shell_cone_region_recovery limbos data _).mpr ⟨s, rfl⟩,
      rfl, data.cone.snd.property s sink⟩
  · intro a b member absent edge
    obtain ⟨c, rfl⟩ := (flat_marked_shell_cone_region_recovery limbos data a).mp member
    rcases b with d | (l | p)
    · exact False.elim (absent ((flat_marked_shell_cone_region_recovery limbos data _).mpr ⟨d, rfl⟩))
    · exact False.elim edge
    · exact congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) edge.1

theorem flat_marked_shell_portal_valid (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :
    T1T2Collapse (flatMarkedShellRelation data) (.inl portal) := by
  let vertices := sumListing cones (sumListing limbos cores)
  exact valid_focus_header vertices.elements vertices.complete
    (flat_marked_shell_assembly_strong cones limbos data)
    (flat_marked_shell_assembly_flat data) (flat_marked_shell_actual_focus cones limbos data)
    (flat_marked_shell_next_focus_valid cones limbos cores data)

end ReducibleFlow.Formal

