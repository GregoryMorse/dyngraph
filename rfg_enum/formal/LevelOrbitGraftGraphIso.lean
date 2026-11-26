module
public import LevelOrbitCanonicalGraftData
public import GraphIso

@[expose] public section

/-! Grafting the actual canonically extracted contents restores every
original edge on the full entry/content/free label carrier. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "data" => levelOrbitCanonicalGraftData vertices complete strong flat seedValid

theorem level_orbit_canonical_graft_external_target {a : V}
    (outside : ¬ LevelOrbitConeCovered E h seeds a) (b : LevelOrbitGraftVertex E h seeds)
    (edge : E a (levelOrbitGraftDecode b)) (nonroot : levelOrbitGraftDecode b ≠ h) :
    ∃ node : Sum (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds),
      E a (levelOrbitAssemblyRepresentative (some node)) ∧ b = levelGraftRepresentative data (some node) := by
  have representative := level_orbit_external_edge_target_representative outside edge nonroot
  cases image : levelOrbitAssemblyCollapse E h seeds (levelOrbitGraftDecode b) with
  | none => exact False.elim (nonroot (level_orbit_assembly_collapse_none_iff.mp image))
  | some node =>
      rw [image] at representative
      refine ⟨node, representative.symm ▸ edge, ?_⟩
      apply label_iso_backward_injective (levelOrbitGraftLabels (strong h))
      change levelOrbitGraftDecode b = levelOrbitGraftDecode (levelGraftRepresentative data (some node))
      rw [level_orbit_canonical_graft_decode_representative vertices complete strong flat seedValid,
        representative]

theorem level_orbit_canonical_graft_cone_edge (x : LevelOrbitConeRoot E h seeds)
    (a : LevelConeContentVertex E h x.val) (b : LevelOrbitGraftVertex E h seeds) :
    levelGraftRelation data (levelGraftConeVertex x a) b ↔ E a.val (levelOrbitGraftDecode b) := by
  let focus := levelOrbitFocusTarget (levelOrbitSelectedFocus vertices complete strong flat seedValid x)
  have restore := level_cone_content_restore_outgoing strong flat
    (level_orbit_selected_focus_spec vertices complete strong flat seedValid x) a (levelOrbitGraftDecode b)
  constructor
  · intro edge
    apply restore.mp
    rcases edge with ⟨target, nonroot, internal, same⟩ | ⟨escape, same⟩
    · left
      refine ⟨target, (congrArg levelOrbitGraftDecode same).symm, ?_, internal⟩
      exact fun equal => nonroot (Subtype.ext equal)
    · right
      refine ⟨?_, ?_⟩
      · rw [same, level_orbit_canonical_graft_decode_focus vertices complete strong flat seedValid]
      · rcases escape with root | nonroot
        · left
          exact ⟨congrArg Subtype.val root.1,
            (level_orbit_canonical_graft_own_escape_iff vertices complete strong flat seedValid x).mp root.2⟩
        · right
          exact ⟨fun equal => nonroot.1 (Subtype.ext equal), nonroot.2⟩
  · intro edge
    rcases restore.mpr edge with ⟨target, same, nonroot, internal⟩ | ⟨same, escape⟩
    · left
      refine ⟨target, fun equal => nonroot (congrArg Subtype.val equal), internal, ?_⟩
      apply label_iso_backward_injective (levelOrbitGraftLabels (strong h))
      exact same.symm
    · right
      refine ⟨?_, ?_⟩
      · rcases escape with root | nonroot
        · left
          exact ⟨Subtype.ext root.1,
            (level_orbit_canonical_graft_own_escape_iff vertices complete strong flat seedValid x).mpr root.2⟩
        · right
          exact ⟨fun equal => nonroot.1 (congrArg Subtype.val equal), nonroot.2⟩
      · apply label_iso_backward_injective (levelOrbitGraftLabels (strong h))
        change levelOrbitGraftDecode b = levelOrbitGraftDecode (levelGraftFocusTarget data x)
        rw [level_orbit_canonical_graft_decode_focus vertices complete strong flat seedValid]
        exact same

theorem level_orbit_canonical_graft_edge_iff (loopless : ∀ v, ¬ E v v)
    (a b : LevelOrbitGraftVertex E h seeds) :
    levelGraftRelation data a b ↔ E (levelOrbitGraftDecode a) (levelOrbitGraftDecode b) := by
  cases a with
  | none =>
      constructor
      · rintro ⟨node, edge, same⟩
        rw [same, level_orbit_canonical_graft_decode_representative vertices complete strong flat seedValid]
        exact edge
      · intro edge
        have outside : ¬ LevelOrbitConeCovered E h seeds h := fun hit => level_orbit_covered_nonroot hit rfl
        have nonroot : levelOrbitGraftDecode b ≠ h := by
          intro same
          rw [same] at edge
          exact loopless h edge
        exact level_orbit_canonical_graft_external_target vertices complete strong flat seedValid outside b edge nonroot
  | some a =>
      cases a with
      | inl pair => exact level_orbit_canonical_graft_cone_edge vertices complete strong flat seedValid pair.fst pair.snd b
      | inr f =>
          constructor
          · rintro (⟨node, edge, same⟩ | ⟨own, same⟩)
            · rw [same, level_orbit_canonical_graft_decode_representative vertices complete strong flat seedValid]
              exact edge
            · rw [same]
              exact (level_orbit_canonical_graft_free_escape_iff vertices complete strong flat seedValid f).mp own
          · intro edge
            classical
            by_cases entry : levelOrbitGraftDecode b = h
            · right
              have original : E f.val h := by
                change E f.val (levelOrbitGraftDecode b) at edge
                rw [entry] at edge
                exact edge
              refine ⟨(level_orbit_canonical_graft_free_escape_iff vertices complete strong flat seedValid f).mpr
                original, ?_⟩
              apply label_iso_backward_injective (levelOrbitGraftLabels (strong h))
              exact entry
            · left
              exact level_orbit_canonical_graft_external_target vertices complete strong flat seedValid
                f.property.2 b edge entry

noncomputable def levelOrbitCanonicalGraftIso (loopless : ∀ v, ¬ E v v) :
    GraphIso E (levelGraftRelation data) :=
  (show GraphIso (levelGraftRelation data) E from
    ⟨levelOrbitGraftDecode, levelOrbitGraftEncode E h seeds,
      level_orbit_graft_encode_decode (strong h), level_orbit_graft_decode_encode E h seeds,
      level_orbit_canonical_graft_edge_iff vertices complete strong flat seedValid loopless⟩).symm

theorem level_orbit_canonical_graft_iso_root (loopless : ∀ v, ¬ E v v) :
    (levelOrbitCanonicalGraftIso vertices complete strong flat seedValid loopless).forward h = none :=
  level_orbit_graft_encode_root E h seeds

end ReducibleFlow.Formal

