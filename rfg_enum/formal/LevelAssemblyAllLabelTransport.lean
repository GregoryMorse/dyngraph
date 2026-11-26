module
public import LevelAssemblyRelabeling

@[expose] public section

/-! Transport both cone and free coordinates of the original assembly,
including its optional physical-free return and all original clauses. -/
namespace ReducibleFlow.Formal

universe u v w z
variable {C : Type u} {D : Type v} {F : Type w} {G : Type z}

def levelAllNodeLabels (cones : LabelIso C D) (frees : LabelIso F G) : LabelIso (Sum C F) (Sum D G) where
  forward := Sum.map cones.forward frees.forward
  backward := Sum.map cones.backward frees.backward
  left_inverse := by
    intro node
    cases node <;> simp [Sum.map, cones.left_inverse, frees.left_inverse]
  right_inverse := by
    intro node
    cases node <;> simp [Sum.map, cones.right_inverse, frees.right_inverse]

def levelAllFedLabels (cones : LabelIso C D) (frees : LabelIso F G) :
    LabelIso (Option (Sum C F)) (Option (Sum D G)) where
  forward := Option.map (levelAllNodeLabels cones frees).forward
  backward := Option.map (levelAllNodeLabels cones frees).backward
  left_inverse := label_iso_option_roundtrip (levelAllNodeLabels cones frees)
  right_inverse := label_iso_option_roundtrip (levelAllNodeLabels cones frees).symm

def transportAllLevelAssemblyData (cones : LabelIso C D) (frees : LabelIso F G)
    (data : LevelAssemblyData C F) : LevelAssemblyData D G where
  focus := fun c => Option.map cones.forward (data.focus (cones.backward c))
  freeEdges := fun f node => data.freeEdges (frees.backward f) ((levelAllNodeLabels cones frees).backward node)
  direct := fun node => data.direct ((levelAllNodeLabels cones frees).backward node)

theorem level_all_transport_focus (cones : LabelIso C D) (frees : LabelIso F G)
    (data : LevelAssemblyData C F) (a b : C) :
    (transportAllLevelAssemblyData cones frees data).focus (cones.forward a) = some (cones.forward b) ↔
      data.focus a = some b := by
  change Option.map cones.forward (data.focus (cones.backward (cones.forward a))) = some (cones.forward b) ↔ _
  rw [cones.left_inverse, label_iso_option_some, cones.left_inverse]

theorem level_all_transport_free_edge (cones : LabelIso C D) (frees : LabelIso F G)
    (data : LevelAssemblyData C F) (f : F) (node : Sum C F) :
    (transportAllLevelAssemblyData cones frees data).freeEdges (frees.forward f)
      ((levelAllNodeLabels cones frees).forward node) ↔ data.freeEdges f node := by
  change data.freeEdges (frees.backward (frees.forward f))
    ((levelAllNodeLabels cones frees).backward ((levelAllNodeLabels cones frees).forward node)) ↔ _
  rw [frees.left_inverse, (levelAllNodeLabels cones frees).left_inverse]

theorem level_all_transport_direct (cones : LabelIso C D) (frees : LabelIso F G)
    (data : LevelAssemblyData C F) (node : Sum C F) :
    (transportAllLevelAssemblyData cones frees data).direct ((levelAllNodeLabels cones frees).forward node) ↔
      data.direct node := by
  change data.direct ((levelAllNodeLabels cones frees).backward ((levelAllNodeLabels cones frees).forward node)) ↔ _
  rw [(levelAllNodeLabels cones frees).left_inverse]

def levelAllFocusIso (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) :
    GraphIso (levelFocusRelation data) (levelFocusRelation (transportAllLevelAssemblyData cones frees data)) where
  forward := cones.forward
  backward := cones.backward
  left_inverse := cones.left_inverse
  right_inverse := cones.right_inverse
  edge_iff := fun a b => (level_all_transport_focus cones frees data a b).symm

def levelAllFreeIso (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) :
    GraphIso (levelFreeRelation data) (levelFreeRelation (transportAllLevelAssemblyData cones frees data)) where
  forward := frees.forward
  backward := frees.backward
  left_inverse := frees.left_inverse
  right_inverse := frees.right_inverse
  edge_iff := fun a b => (level_all_transport_free_edge cones frees data a (.inr b)).symm

theorem level_all_transport_internal (cones : LabelIso C D) (frees : LabelIso F G)
    (data : LevelAssemblyData C F) (a b : Sum C F) :
    levelInternalRelation (transportAllLevelAssemblyData cones frees data)
      ((levelAllNodeLabels cones frees).forward a) ((levelAllNodeLabels cones frees).forward b) ↔
        levelInternalRelation data a b := by
  cases a with
  | inl a =>
      cases b with
      | inl b => exact level_all_transport_focus cones frees data a b
      | inr b => exact Iff.rfl
  | inr a => exact level_all_transport_free_edge cones frees data a b

def levelAllFedIso (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) :
    GraphIso (levelFedRelation data) (levelFedRelation (transportAllLevelAssemblyData cones frees data)) where
  forward := (levelAllFedLabels cones frees).forward
  backward := (levelAllFedLabels cones frees).backward
  left_inverse := (levelAllFedLabels cones frees).left_inverse
  right_inverse := (levelAllFedLabels cones frees).right_inverse
  edge_iff := by
    intro a b
    cases a <;> cases b
    · exact Iff.rfl
    · exact (level_all_transport_direct cones frees data _).symm
    · exact Iff.rfl
    · exact (level_all_transport_internal cones frees data _ _).symm

theorem level_all_transport_cone_kind (cones : LabelIso C D) (frees : LabelIso F G)
    (node : Option (Sum C F)) : LevelConeNode ((levelAllFedLabels cones frees).forward node) ↔ LevelConeNode node := by
  cases node with
  | none => exact Iff.rfl
  | some node => cases node <;> exact Iff.rfl

theorem level_all_transport_coverage (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) :
    ConeAvoidCoverage (levelFedRelation (transportAllLevelAssemblyData cones frees data)) none LevelConeNode ↔
      ConeAvoidCoverage (levelFedRelation data) none LevelConeNode :=
  (iso_cone_avoid_coverage_iff (levelAllFedIso cones frees data) none LevelConeNode LevelConeNode
    (level_all_transport_cone_kind cones frees)).symm

theorem level_all_transport_spec (cones : LabelIso C D) (frees : LabelIso F G)
    (data : LevelAssemblyData C F) (sourceAllowed : C → Prop) (targetAllowed : D → Prop) (ret : Option F)
    (valid : LevelAssemblySpec data sourceAllowed ret)
    (allowed : ∀ c, targetAllowed (cones.forward c) ↔ sourceAllowed c) :
    LevelAssemblySpec (transportAllLevelAssemblyData cones frees data) targetAllowed (ret.map frees.forward) := by
  refine ⟨graph_iso_acyclic (levelAllFocusIso cones frees data) valid.1,
    graph_iso_acyclic (levelAllFreeIso cones frees data) valid.2.1, ?_, ?_, ?_⟩
  · intro r selected node
    exact valid.2.2.1 (frees.backward r) ((label_iso_option_some frees ret r).mp selected)
      ((levelAllNodeLabels cones frees).backward node)
  · intro c unallowed
    have sourceUnallowed : ¬ sourceAllowed (cones.backward c) := by
      intro marked
      have mapped := (allowed (cones.backward c)).mpr marked
      rw [cones.right_inverse] at mapped
      exact unallowed mapped
    obtain ⟨a, incoming⟩ := valid.2.2.2.1 (cones.backward c) sourceUnallowed
    refine ⟨cones.forward a, ?_⟩
    change Option.map cones.forward (data.focus (cones.backward (cones.forward a))) = some c
    rw [cones.left_inverse, incoming, Option.map_some, cones.right_inverse]
  · exact (level_all_transport_coverage cones frees data).mpr valid.2.2.2.2

theorem level_all_transport_roundtrip (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) :
    transportAllLevelAssemblyData cones.symm frees.symm (transportAllLevelAssemblyData cones frees data) = data := by
  apply level_assembly_data_ext
  · funext c
    change Option.map cones.backward (Option.map cones.forward (data.focus (cones.backward (cones.forward c)))) = _
    rw [cones.left_inverse]
    exact label_iso_option_roundtrip cones _
  · funext f node
    cases node <;> simp [transportAllLevelAssemblyData, levelAllNodeLabels, LabelIso.symm,
      Sum.map, cones.left_inverse, frees.left_inverse]
  · funext node
    cases node <;> simp [transportAllLevelAssemblyData, levelAllNodeLabels, LabelIso.symm,
      Sum.map, cones.left_inverse, frees.left_inverse]

end ReducibleFlow.Formal

