module
public import LevelOrbitFixedGraftData

@[expose] public section

/-! Canonically extracted fixed-label data reconstruct the exact original
edge relation on V, with every cone interior and separate escape retained. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "partition" => levelOrbitPartialPartition (seeds := seeds) (strong h)
local notation "roots" => levelOrbitPartialRootLabels (seeds := seeds) (strong h)
local notation "frees" => levelOrbitPartialFreeLabels (seeds := seeds) (strong h)
local notation "original" => levelOrbitCanonicalGraftData vertices complete strong flat seedValid
local notation "data" => levelOrbitFixedGraftData vertices complete strong flat seedValid

theorem level_orbit_fixed_decode_mapped_representative
    (node : Sum (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds)) :
    levelPartialGraftDecode partition
      (levelGraftRepresentative data (some ((levelAllNodeLabels (roots) (frees)).forward node))) =
      levelOrbitAssemblyRepresentative (some node) := by
  cases node <;> rfl

theorem level_orbit_fixed_decode_representative (node : Option (Sum (LevelPartialRoot partition) (LevelPartialFree partition))) :
    levelPartialGraftDecode partition (levelGraftRepresentative data node) =
      levelOrbitAssemblyRepresentative ((levelAllFedLabels (roots) (frees)).backward node) := by
  cases node with
  | none => rfl
  | some node => cases node <;> rfl

theorem level_orbit_fixed_decode_focus (c : LevelPartialRoot partition) :
    levelPartialGraftDecode partition (levelGraftFocusTarget data c) =
      levelOrbitFocusTarget (levelOrbitSelectedFocus vertices complete strong flat seedValid ((roots).backward c)) := by
  change levelPartialGraftDecode partition (levelGraftRepresentative data
    ((Option.map (roots).forward (levelOrbitSelectedFocus vertices complete strong flat seedValid ((roots).backward c))).map Sum.inl)) = _
  cases levelOrbitSelectedFocus vertices complete strong flat seedValid ((roots).backward c) <;> rfl

theorem level_orbit_fixed_graft_own_escape_iff (c : LevelPartialRoot partition) :
    (data).ownEscape c = true ↔ E c.val
      (levelOrbitFocusTarget (levelOrbitSelectedFocus vertices complete strong flat seedValid ((roots).backward c))) :=
  level_orbit_canonical_graft_own_escape_iff vertices complete strong flat seedValid ((roots).backward c)

theorem level_orbit_fixed_graft_free_escape_iff (f : LevelPartialFree partition) :
    (data).freeEscape f = true ↔ E f.val h :=
  level_orbit_canonical_graft_free_escape_iff vertices complete strong flat seedValid ((frees).backward f)

theorem level_orbit_fixed_external_target {a : V} (outside : ¬ LevelOrbitConeCovered E h seeds a)
    (b : LevelPartialGraftVertex partition) (edge : E a (levelPartialGraftDecode partition b))
    (nonroot : levelPartialGraftDecode partition b ≠ h) :
    ∃ node : Sum (LevelPartialRoot partition) (LevelPartialFree partition),
      E a (levelOrbitAssemblyRepresentative ((levelAllFedLabels (roots) (frees)).backward (some node))) ∧
      b = levelGraftRepresentative data (some node) := by
  have representative := level_orbit_external_edge_target_representative outside edge nonroot
  cases image : levelOrbitAssemblyCollapse E h seeds (levelPartialGraftDecode partition b) with
  | none => exact False.elim (nonroot (level_orbit_assembly_collapse_none_iff.mp image))
  | some node =>
      rw [image] at representative
      refine ⟨(levelAllNodeLabels (roots) (frees)).forward node, ?_, ?_⟩
      · change E a (levelOrbitAssemblyRepresentative
          (some ((levelAllNodeLabels (roots) (frees)).backward ((levelAllNodeLabels (roots) (frees)).forward node))))
        rw [(levelAllNodeLabels (roots) (frees)).left_inverse, representative]
        exact edge
      · apply label_iso_backward_injective (levelPartialGraftLabels partition)
        change levelPartialGraftDecode partition b = levelPartialGraftDecode partition
          (levelGraftRepresentative data (some ((levelAllNodeLabels (roots) (frees)).forward node)))
        rw [level_orbit_fixed_decode_mapped_representative vertices complete strong flat seedValid, representative]

theorem level_orbit_fixed_graft_cone_edge (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c)
    (b : LevelPartialGraftVertex partition) :
    levelGraftRelation data (levelGraftConeVertex c a) b ↔ E a.val (levelPartialGraftDecode partition b) := by
  let labels := levelOrbitFixedContentLabels strong c
  let oldRoot := (roots).backward c
  have restore := level_cone_content_restore_outgoing strong flat
    (level_orbit_selected_focus_spec vertices complete strong flat seedValid oldRoot)
    (labels.backward a) (levelPartialGraftDecode partition b)
  constructor
  · intro edge
    apply restore.mp
    rcases edge with ⟨target, nonroot, internal, same⟩ | ⟨escape, same⟩
    · left
      refine ⟨labels.backward target, (congrArg (levelPartialGraftDecode partition) same).symm, ?_, internal⟩
      exact fun equal => nonroot (Subtype.ext equal)
    · right
      refine ⟨?_, ?_⟩
      · rw [same, level_orbit_fixed_decode_focus vertices complete strong flat seedValid]
      · rcases escape with root | nonroot
        · left
          exact ⟨congrArg Subtype.val root.1,
            (level_orbit_fixed_graft_own_escape_iff vertices complete strong flat seedValid c).mp root.2⟩
        · right
          exact ⟨fun equal => nonroot.1 (Subtype.ext equal), nonroot.2⟩
  · intro edge
    rcases restore.mpr edge with ⟨target, same, nonroot, internal⟩ | ⟨same, escape⟩
    · left
      refine ⟨labels.forward target, fun equal => nonroot (congrArg Subtype.val equal), ?_, ?_⟩
      · change (original).content oldRoot (labels.backward a) (labels.backward (labels.forward target))
        rw [labels.left_inverse]
        exact internal
      · apply label_iso_backward_injective (levelPartialGraftLabels partition)
        exact same.symm
    · right
      refine ⟨?_, ?_⟩
      · rcases escape with root | nonroot
        · left
          exact ⟨Subtype.ext root.1,
            (level_orbit_fixed_graft_own_escape_iff vertices complete strong flat seedValid c).mpr root.2⟩
        · right
          exact ⟨fun equal => nonroot.1 (congrArg Subtype.val equal), nonroot.2⟩
      · apply label_iso_backward_injective (levelPartialGraftLabels partition)
        change levelPartialGraftDecode partition b = levelPartialGraftDecode partition (levelGraftFocusTarget data c)
        rw [level_orbit_fixed_decode_focus vertices complete strong flat seedValid]
        exact same

theorem level_orbit_fixed_graft_edge_iff (loopless : ∀ v, ¬ E v v) (a b : LevelPartialGraftVertex partition) :
    levelGraftRelation data a b ↔ E (levelPartialGraftDecode partition a) (levelPartialGraftDecode partition b) := by
  cases a with
  | none =>
      constructor
      · rintro ⟨node, edge, same⟩
        rw [same, level_orbit_fixed_decode_representative vertices complete strong flat seedValid]
        exact edge
      · intro edge
        have outside : ¬ LevelOrbitConeCovered E h seeds h := fun hit => level_orbit_covered_nonroot hit rfl
        have nonroot : levelPartialGraftDecode partition b ≠ h := by
          intro same
          rw [same] at edge
          exact loopless h edge
        exact level_orbit_fixed_external_target vertices complete strong flat seedValid outside b edge nonroot
  | some a =>
      cases a with
      | inl pair => exact level_orbit_fixed_graft_cone_edge vertices complete strong flat seedValid pair.fst pair.snd b
      | inr f =>
          constructor
          · rintro (⟨node, edge, same⟩ | ⟨own, same⟩)
            · rw [same, level_orbit_fixed_decode_representative vertices complete strong flat seedValid]
              exact edge
            · rw [same]
              exact (level_orbit_fixed_graft_free_escape_iff vertices complete strong flat seedValid f).mp own
          · intro edge
            classical
            by_cases entry : levelPartialGraftDecode partition b = h
            · right
              have originalEdge : E f.val h := by
                change E f.val (levelPartialGraftDecode partition b) at edge
                rw [entry] at edge
                exact edge
              refine ⟨(level_orbit_fixed_graft_free_escape_iff vertices complete strong flat seedValid f).mpr originalEdge, ?_⟩
              apply label_iso_backward_injective (levelPartialGraftLabels partition)
              exact entry
            · left
              exact level_orbit_fixed_external_target vertices complete strong flat seedValid
                ((frees).backward f).property.2 b edge entry

theorem level_orbit_fixed_graft_relation_eq (loopless : ∀ v, ¬ E v v) :
    levelPartialGraftRelation partition data = E := by
  funext a b
  apply propext
  change levelGraftRelation data (levelPartialGraftEncode partition a) (levelPartialGraftEncode partition b) ↔ E a b
  have checked := level_orbit_fixed_graft_edge_iff vertices complete strong flat seedValid loopless
    (levelPartialGraftEncode partition a) (levelPartialGraftEncode partition b)
  simpa only [level_partial_graft_decode_encode] using checked

end ReducibleFlow.Formal

