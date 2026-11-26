module
public import FlatMarkedShellDataRecovery

@[expose] public section

/-! The permitted pool is exactly the actual pool of the assembled shell. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

theorem flat_marked_shell_focus_reach_confined {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (v : Sum C (Sum L P))
    (path : Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
      (.inr (.inr focus)) v) :
    ∃ p, v = .inr (.inr p) ∧ Reach (deleteVertex data.core.val entry) focus p := by
  induction path with
  | refl => exact ⟨focus, rfl, .refl⟩
  | @tail a b before edge ih =>
    obtain ⟨p, rfl, reached⟩ := ih
    rcases b with c | (l | q)
    · rcases data.portalSupported p edge.2.2.2 with same | absent
      · exact False.elim (edge.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same))
      · exact False.elim (absent reached)
    · rcases data.limboSupported p l edge.2.2 with same | absent
      · exact False.elim (edge.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same))
      · exact False.elim (absent reached)
    · exact ⟨q, rfl, .tail reached
        ⟨fun same => edge.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same),
         fun same => edge.2.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same), edge.2.2⟩⟩

theorem flat_marked_shell_focus_core_reach_iff {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (p : P) :
    Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
      (.inr (.inr focus)) (.inr (.inr p)) ↔ Reach (deleteVertex data.core.val entry) focus p := by
  constructor
  · intro path
    obtain ⟨q, same, reached⟩ := flat_marked_shell_focus_reach_confined data _ path
    have equal : p = q := Sum.inr.inj (Sum.inr.inj same)
    exact equal.symm ▸ reached
  · intro path
    exact reach_map (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P)))
      (fun _ _ edge => ⟨fun same => by cases same; exact edge.1 rfl,
        fun same => by cases same; exact edge.2.1 rfl, edge.2.2⟩) path

theorem flat_marked_shell_eligible_pool_recovery {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (v : Sum C (Sum L P)) :
    FlatMarkedEligibleShellPool (flatMarkedShellRelation data) (.inr (.inr entry))
      (.inl portal) (.inr (.inr focus)) v ↔
    ∃ p, v = .inr (.inr p) ∧ (p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p) := by
  constructor
  · intro eligible
    obtain ⟨p, rfl⟩ := (flat_marked_shell_core_region_recovery data v).mp eligible.1
    refine ⟨p, rfl, ?_⟩
    rcases eligible.2 with same | absent
    · exact Or.inl (Sum.inr.inj (Sum.inr.inj same))
    · exact Or.inr (fun path => absent ((flat_marked_shell_focus_core_reach_iff data p).mpr path))
  · rintro ⟨p, rfl, same | absent⟩
    · exact ⟨(flat_marked_shell_core_region_recovery data _).mpr ⟨p, rfl⟩,
        Or.inl (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same)⟩
    · exact ⟨(flat_marked_shell_core_region_recovery data _).mpr ⟨p, rfl⟩,
        Or.inr (fun path => absent ((flat_marked_shell_focus_core_reach_iff data p).mp path))⟩

noncomputable def flatMarkedShellPoolLabels {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) :
    LabelIso {p : P // p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p}
      {v // FlatMarkedEligibleShellPool (flatMarkedShellRelation data) (.inr (.inr entry))
        (.inl portal) (.inr (.inr focus)) v} where
  forward p := ⟨.inr (.inr p.val), (flat_marked_shell_eligible_pool_recovery data _).mpr
    ⟨p.val, rfl, p.property⟩⟩
  backward v :=
    let recovered := (flat_marked_shell_eligible_pool_recovery data v.val).mp v.property
    ⟨Classical.choose recovered, (Classical.choose_spec recovered).2⟩
  left_inverse p := Subtype.ext (Sum.inr.inj (Sum.inr.inj (Classical.choose_spec
    ((flat_marked_shell_eligible_pool_recovery data (.inr (.inr p.val))).mp
      ((flat_marked_shell_eligible_pool_recovery data _).mpr ⟨p.val, rfl, p.property⟩))).1.symm))
  right_inverse v := Subtype.ext (Classical.choose_spec
    ((flat_marked_shell_eligible_pool_recovery data v.val).mp v.property)).1.symm

theorem flat_marked_shell_actual_pool_cardinality (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :
    (subtypeListing (sumListing cones (sumListing limbos cores))
      (FlatMarkedEligibleShellPool (flatMarkedShellRelation data) (.inr (.inr entry))
        (.inl portal) (.inr (.inr focus)))).elements.length =
    (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p)).elements.length := by
  let iso := flatMarkedShellPoolLabels data
  exact (bijection_listing_length _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse).symm

end ReducibleFlow.Formal

