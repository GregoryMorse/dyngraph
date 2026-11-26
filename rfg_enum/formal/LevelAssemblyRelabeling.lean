module
public import LevelAssemblyDegreeKeys
public import ConeCoverageRelabeling
public import GraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {D : Type v} {F : Type w}

def levelConeNodeLabels (labels : LabelIso C D) : LabelIso (Sum C F) (Sum D F) where
  forward := Sum.map labels.forward id
  backward := Sum.map labels.backward id
  left_inverse := by
    intro node
    cases node <;> simp [Sum.map, labels.left_inverse]
  right_inverse := by
    intro node
    cases node <;> simp [Sum.map, labels.right_inverse]

def levelConeFedLabels (labels : LabelIso C D) : LabelIso (Option (Sum C F)) (Option (Sum D F)) where
  forward := Option.map (levelConeNodeLabels labels).forward
  backward := Option.map (levelConeNodeLabels labels).backward
  left_inverse := label_iso_option_roundtrip (levelConeNodeLabels labels)
  right_inverse := label_iso_option_roundtrip (levelConeNodeLabels labels).symm

/-- Only cone coordinates are moved; every free and the optional return
retain their actual labels. No optional edge is added or removed. -/
def transportLevelAssemblyData (labels : LabelIso C D) (data : LevelAssemblyData C F) :
    LevelAssemblyData D F where
  focus := fun c => Option.map labels.forward (data.focus (labels.backward c))
  freeEdges := fun f node => data.freeEdges f ((levelConeNodeLabels labels).backward node)
  direct := fun node => data.direct ((levelConeNodeLabels labels).backward node)

theorem level_transport_focus_some (labels : LabelIso C D) (data : LevelAssemblyData C F) (a b : C) :
    (transportLevelAssemblyData labels data).focus (labels.forward a) = some (labels.forward b) ↔
      data.focus a = some b := by
  change Option.map labels.forward (data.focus (labels.backward (labels.forward a))) = some (labels.forward b) ↔ _
  rw [labels.left_inverse, label_iso_option_some, labels.left_inverse]

def levelTransportFocusIso (labels : LabelIso C D) (data : LevelAssemblyData C F) :
    GraphIso (levelFocusRelation data) (levelFocusRelation (transportLevelAssemblyData labels data)) where
  forward := labels.forward
  backward := labels.backward
  left_inverse := labels.left_inverse
  right_inverse := labels.right_inverse
  edge_iff := fun a b => (level_transport_focus_some labels data a b).symm

theorem level_transport_free_edge (labels : LabelIso C D) (data : LevelAssemblyData C F)
    (f : F) (node : Sum C F) :
    (transportLevelAssemblyData labels data).freeEdges f ((levelConeNodeLabels labels).forward node) ↔
      data.freeEdges f node := by
  change data.freeEdges f ((levelConeNodeLabels labels).backward ((levelConeNodeLabels labels).forward node)) ↔ _
  rw [(levelConeNodeLabels labels).left_inverse]

theorem level_transport_direct (labels : LabelIso C D) (data : LevelAssemblyData C F) (node : Sum C F) :
    (transportLevelAssemblyData labels data).direct ((levelConeNodeLabels labels).forward node) ↔ data.direct node := by
  change data.direct ((levelConeNodeLabels labels).backward ((levelConeNodeLabels labels).forward node)) ↔ _
  rw [(levelConeNodeLabels labels).left_inverse]

theorem level_transport_internal_edge (labels : LabelIso C D) (data : LevelAssemblyData C F)
    (a b : Sum C F) :
    levelInternalRelation (transportLevelAssemblyData labels data)
      ((levelConeNodeLabels labels).forward a) ((levelConeNodeLabels labels).forward b) ↔
        levelInternalRelation data a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact level_transport_focus_some labels data a b
    | inr b => rfl
  | inr a => exact level_transport_free_edge labels data a b

def levelTransportFedIso (labels : LabelIso C D) (data : LevelAssemblyData C F) :
    GraphIso (levelFedRelation data) (levelFedRelation (transportLevelAssemblyData labels data)) where
  forward := (levelConeFedLabels labels).forward
  backward := (levelConeFedLabels labels).backward
  left_inverse := (levelConeFedLabels labels).left_inverse
  right_inverse := (levelConeFedLabels labels).right_inverse
  edge_iff := by
    intro a b
    cases a <;> cases b
    · rfl
    · exact (level_transport_direct labels data _).symm
    · rfl
    · exact (level_transport_internal_edge labels data _ _).symm

theorem level_transport_cone_kind (labels : LabelIso C D) (node : Option (Sum C F)) :
    LevelConeNode ((levelConeFedLabels labels).forward node) ↔ LevelConeNode node := by
  cases node with
  | none => rfl
  | some node => cases node <;> rfl

theorem level_transport_coverage (labels : LabelIso C D) (data : LevelAssemblyData C F) :
    ConeAvoidCoverage (levelFedRelation (transportLevelAssemblyData labels data)) none LevelConeNode ↔
      ConeAvoidCoverage (levelFedRelation data) none LevelConeNode :=
  (iso_cone_avoid_coverage_iff (levelTransportFedIso labels data) none LevelConeNode LevelConeNode
    (level_transport_cone_kind labels)).symm

theorem level_assembly_data_ext {first second : LevelAssemblyData C F}
    (focus : first.focus = second.focus) (edges : first.freeEdges = second.freeEdges)
    (direct : first.direct = second.direct) : first = second := by
  cases first
  cases second
  cases focus
  cases edges
  cases direct
  rfl

theorem level_transport_roundtrip (labels : LabelIso C D) (data : LevelAssemblyData C F) :
    transportLevelAssemblyData labels.symm (transportLevelAssemblyData labels data) = data := by
  have focus : (transportLevelAssemblyData labels.symm (transportLevelAssemblyData labels data)).focus = data.focus := by
    funext c
    change Option.map labels.backward (Option.map labels.forward (data.focus (labels.backward (labels.forward c)))) = _
    rw [labels.left_inverse]
    exact label_iso_option_roundtrip labels _
  have edges : (transportLevelAssemblyData labels.symm (transportLevelAssemblyData labels data)).freeEdges = data.freeEdges := by
    funext f node
    cases node <;> simp [transportLevelAssemblyData, levelConeNodeLabels, LabelIso.symm, Sum.map, labels.left_inverse]
  have direct : (transportLevelAssemblyData labels.symm (transportLevelAssemblyData labels data)).direct = data.direct := by
    funext node
    cases node <;> simp [transportLevelAssemblyData, levelConeNodeLabels, LabelIso.symm, Sum.map, labels.left_inverse]
  exact level_assembly_data_ext focus edges direct

/-- The portal condition can be supplied separately: a relabeling need
not preserve the allowed set pointwise when its targeted set is fixed. -/
theorem level_transport_spec (labels : LabelIso C D) (data : LevelAssemblyData C F)
    (sourceAllowed : C → Prop) (targetAllowed : D → Prop) (ret : Option F)
    (valid : LevelAssemblySpec data sourceAllowed ret)
    (portals : ∀ c, ¬ targetAllowed c → ∃ a, (transportLevelAssemblyData labels data).focus a = some c) :
    LevelAssemblySpec (transportLevelAssemblyData labels data) targetAllowed ret := by
  refine ⟨graph_iso_acyclic (levelTransportFocusIso labels data) valid.1, ?_, ?_, portals, ?_⟩
  · exact valid.2.1
  · intro r selected node
    exact valid.2.2.1 r selected ((levelConeNodeLabels labels).backward node)
  · exact (level_transport_coverage labels data).mpr valid.2.2.2.2

end ReducibleFlow.Formal

