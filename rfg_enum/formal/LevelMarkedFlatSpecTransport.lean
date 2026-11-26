module
public import LevelRefinedSourceNumericKeyConvolution

@[expose] public section

/-! Transport the FULL ORIGINAL marked-flat/physical-return spec.
Return deletion uses actual survivor carriers, not ambient isolated labels. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def levelMarkedTransportReturnSurvivorIso (labels : LabelIso V W) (E : V → V → Prop) (r : V) (s : W)
    (returns : labels.forward r = s) :
    GraphIso (inducedRelation E (fun vertex => vertex ≠ r))
      (inducedRelation (transportedRelation labels E) (fun vertex => vertex ≠ s)) where
  forward := fun vertex => ⟨labels.forward vertex.val, fun same => vertex.property (label_iso_injective labels (same.trans returns.symm))⟩
  backward := fun vertex => ⟨labels.backward vertex.val, fun same => vertex.property
    (((labels.right_inverse vertex.val).symm.trans (congrArg labels.forward same)).trans returns)⟩
  left_inverse := fun _ => Subtype.ext (labels.left_inverse _)
  right_inverse := fun _ => Subtype.ext (labels.right_inverse _)
  edge_iff := by
    intro first second
    change E first.val second.val ↔ E (labels.backward (labels.forward first.val)) (labels.backward (labels.forward second.val))
    rw [labels.left_inverse, labels.left_inverse]

theorem level_marked_flat_spec_transport (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (E : V → V → Prop) (h : V) (seeds : V → Prop) (ret : Option V)
    (spec : LevelMarkedFlatSpec E h seeds ret) :
    LevelMarkedFlatSpec (transportedRelation labels E) (labels.forward h)
      (fun vertex => seeds (labels.backward vertex)) (ret.map labels.forward) where
  seedNonroot := by
    intro vertex seed same
    apply spec.seedNonroot (labels.backward vertex) seed
    exact (congrArg labels.backward same).trans (labels.left_inverse h)
  properReturn := by
    intro vertex returned
    have original := (label_iso_option_some labels ret vertex).mp returned
    have proper := spec.properReturn (labels.backward vertex) original
    refine ⟨?_, proper.2⟩
    intro same
    apply proper.1
    exact (labels.left_inverse h).symm.trans (congrArg labels.backward same)
  strong := graph_iso_strong (transportedRelationIso labels E) spec.strong
  flat := graph_iso_acyclic ((transportedRelationIso labels E).deleted h) spec.flat
  loopless := fun vertex => spec.loopless (labels.backward vertex)
  marked := by
    intro vertex seed
    have collapsed := (finite_graph_iso_collapse_iff source target (transportedRelationIso labels E)
      (labels.backward vertex) (spec.strong (labels.backward vertex))).mp (spec.marked (labels.backward vertex) seed)
    simpa only [transportedRelationIso, labels.right_inverse] using collapsed
  physical := by
    intro vertex returned
    have original := (label_iso_option_some labels ret vertex).mp returned
    have physical := spec.physical (labels.backward vertex) original
    refine ⟨?_, ?_⟩
    · exact graph_iso_strong (levelMarkedTransportReturnSurvivorIso labels E (labels.backward vertex) vertex
        (labels.right_inverse vertex)) physical.1
    · intro other
      change E (labels.backward vertex) (labels.backward other) ↔ other = labels.forward h
      rw [physical.2 (labels.backward other)]
      exact ⟨fun same => (labels.right_inverse other).symm.trans (congrArg labels.forward same),
        fun same => (congrArg labels.backward same).trans (labels.left_inverse h)⟩

end ReducibleFlow.Formal

