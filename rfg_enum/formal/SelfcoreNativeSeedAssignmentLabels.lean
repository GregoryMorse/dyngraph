module
public import SelfcorePhysicalTaggedCodeRowRelabel

@[expose] public section

/-! Canonical finite coordinates for ACTUAL native terminal return rows,
and BOTH unrestricted initial assignment maps. Retagging keeps the genuine
native return graph, physical entry/mark and complete carrier unchanged. -/
namespace ReducibleFlow.Formal

noncomputable def selfcoreNativeSeedReturnRowLabels {parts : Nat} (seed : SelfcoreNativeChainState parts) :
    LabelIso (Fin (subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length)
      {a : seed.carrier // seed.returned.graph.val (some a) none} :=
  (listingLabelIso (subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none))).symm

noncomputable def selfcoreNativeSeedAssignmentLabels {oldParts : Nat}
    (seed : SelfcoreNativeChainState oldParts) (parts : Nat) :
  LabelIso (Fin (subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length → Fin parts)
    ({a : seed.carrier // seed.returned.graph.val (some a) none} → Fin parts) := by
  let labels := selfcoreNativeSeedReturnRowLabels seed
  exact {
    forward := fun tag a => tag (labels.backward a)
    backward := fun tag a => tag (labels.forward a)
    left_inverse := fun tag => by funext a; exact congrArg tag (labels.left_inverse a)
    right_inverse := fun tag => by funext a; exact congrArg tag (labels.right_inverse a) }

def selfcoreNativeSeedRetag {oldParts : Nat} (seed : SelfcoreNativeChainState oldParts) (parts : Nat)
    (assignment : {a : seed.carrier // seed.returned.graph.val (some a) none} → Fin parts) :
    SelfcoreNativeChainState parts :=
  ⟨seed.carrier,seed.vertices,seed.point,seed.mark,seed.returned,assignment⟩

theorem selfcore_actual_NATIVE_seed_ALL_finite_row_tags_recovered {oldParts : Nat}
    (seed : SelfcoreNativeChainState oldParts) (parts : Nat)
    (tag : Fin (subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length → Fin parts) :
  ∀ q,(selfcoreNativeSeedRetag seed parts ((selfcoreNativeSeedAssignmentLabels seed parts).forward tag)).assignment
      ((selfcoreNativeSeedReturnRowLabels seed).forward q)=tag q := by
  intro q
  change tag ((selfcoreNativeSeedReturnRowLabels seed).backward ((selfcoreNativeSeedReturnRowLabels seed).forward q))=tag q
  rw [(selfcoreNativeSeedReturnRowLabels seed).left_inverse]

end ReducibleFlow.Formal

