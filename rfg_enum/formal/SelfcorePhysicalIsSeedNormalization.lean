module
public import SelfcoreLiteralIsSeedInverse

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcorePhysicalIsGraphRelabel {V W : Type} (target : FiniteListing W)
    (labels : LabelIso V W) (h x r : V) (h2 x2 r2 : W)
    (rootRole : labels.forward h=h2) (markRole : labels.forward x=x2) (returnRole : labels.forward r=r2)
    (primitive : FlatMarkedWholeIsGraph V h x r) : FlatMarkedWholeIsGraph W h2 x2 r2 := by
  let E := fun a b : W => primitive.val.val.val (labels.backward a) (labels.backward b)
  let iso : GraphIso primitive.val.val.val E := {
    forward := labels.forward
    backward := labels.backward
    left_inverse := labels.left_inverse
    right_inverse := labels.right_inverse
    edge_iff := by intro a b; change _ ↔ primitive.val.val.val _ _; rw [labels.left_inverse,labels.left_inverse] }
  have strong := graph_iso_strong iso primitive.val.val.property.1
  have flat := graph_iso_acyclic (iso.deleted h) primitive.val.val.property.2.1
  change Acyclic (deleteVertex E (labels.forward h)) at flat
  rw [rootRole] at flat
  have valid := iso_hu iso (collapse_hu primitive.val.property)
  change HUreducible E (labels.forward x) at valid
  rw [markRole] at valid
  refine ⟨⟨⟨E,strong,flat,?_⟩,?_⟩,?_,?_⟩
  · intro a
    exact primitive.val.val.property.2.2 (labels.backward a)
  · exact (finite_collapse_iff_hu target.elements target.complete (strong x2)).mpr valid
  · intro b edge
    have returned : labels.backward r2=r :=
      (congrArg labels.backward returnRole).symm.trans (labels.left_inverse r)
    change primitive.val.val.val (labels.backward r2) (labels.backward b) at edge
    rw [returned] at edge
    have root := primitive.property.1 (labels.backward b) edge
    exact (labels.right_inverse b).symm.trans ((congrArg labels.forward root).trans rootRole)
  · have marked : ∀ a,labels.forward a≠r2 ↔ a≠r := by
      intro a
      rw [← returnRole]
      exact ⟨fun different same => different (congrArg labels.forward same),fun different same => different (label_iso_injective labels same)⟩
    let survivors := markedSubtypeLabels labels (fun a => a≠r) (fun a => a≠r2) marked
    let survivorIso : GraphIso (inducedRelation primitive.val.val.val (fun a => a≠r))
        (inducedRelation E (fun a => a≠r2)) := {
      forward := survivors.forward
      backward := survivors.backward
      left_inverse := survivors.left_inverse
      right_inverse := survivors.right_inverse
      edge_iff := by
        intro a b
        change primitive.val.val.val a.val b.val ↔
          primitive.val.val.val (labels.backward (labels.forward a.val)) (labels.backward (labels.forward b.val))
        rw [labels.left_inverse,labels.left_inverse] }
    exact graph_iso_strong survivorIso primitive.property.2

noncomputable def selfcorePhysicalIsGraphLabels {V W : Type} (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (h x r : V) (h2 x2 r2 : W)
    (rootRole : labels.forward h=h2) (markRole : labels.forward x=x2) (returnRole : labels.forward r=r2) :
    LabelIso (FlatMarkedWholeIsGraph V h x r) (FlatMarkedWholeIsGraph W h2 x2 r2) where
  forward := selfcorePhysicalIsGraphRelabel target labels h x r h2 x2 r2 rootRole markRole returnRole
  backward := selfcorePhysicalIsGraphRelabel source labels.symm h2 x2 r2 h x r
    ((congrArg labels.backward rootRole).symm.trans (labels.left_inverse h))
    ((congrArg labels.backward markRole).symm.trans (labels.left_inverse x))
    ((congrArg labels.backward returnRole).symm.trans (labels.left_inverse r))
  left_inverse := by
    intro graph
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    change graph.val.val.val (labels.backward (labels.forward a)) (labels.backward (labels.forward b))=graph.val.val.val a b
    rw [labels.left_inverse,labels.left_inverse]
  right_inverse := by
    intro graph
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    change graph.val.val.val (labels.forward (labels.backward a)) (labels.forward (labels.backward b))=graph.val.val.val a b
    rw [labels.right_inverse,labels.right_inverse]

noncomputable def SelfcorePhysicalIsSeedData (V : Type) (h x r : V) (parts : Nat) :=
  (graph : FlatMarkedWholeIsGraph V h x r) × ({a : V // graph.val.val.val a r} → Fin parts)

noncomputable def selfcorePhysicalIsSeedRelabel {V W : Type} (target : FiniteListing W)
    (labels : LabelIso V W) (h x r : V) (h2 x2 r2 : W)
    (rootRole : labels.forward h=h2) (markRole : labels.forward x=x2) (returnRole : labels.forward r=r2)
    (parts : Nat) (seed : SelfcorePhysicalIsSeedData V h x r parts) : SelfcorePhysicalIsSeedData W h2 x2 r2 parts := by
  refine ⟨selfcorePhysicalIsGraphRelabel target labels h x r h2 x2 r2 rootRole markRole returnRole seed.fst,?_⟩
  intro row
  have edge := row.property
  change seed.fst.val.val.val (labels.backward row.val) (labels.backward r2) at edge
  have returned : labels.backward r2=r := (congrArg labels.backward returnRole).symm.trans (labels.left_inverse r)
  rw [returned] at edge
  exact seed.snd ⟨labels.backward row.val,edge⟩

public theorem physicalSeedEquality {V : Type} {h x r : V} {parts : Nat}
    (first second : SelfcorePhysicalIsSeedData V h x r parts) (graphs : first.fst=second.fst)
    (tags : ∀ a b,a.val=b.val → first.snd a=second.snd b) : first=second := by
  cases first with
  | mk fg ft =>
    cases second with
    | mk sg st =>
      cases graphs
      have same : ft=st := funext (fun a => tags a a rfl)
      cases same
      rfl

noncomputable def selfcorePhysicalIsSeedLabels {V W : Type} (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (h x r : V) (h2 x2 r2 : W)
    (rootRole : labels.forward h=h2) (markRole : labels.forward x=x2) (returnRole : labels.forward r=r2)
    (parts : Nat) :
    LabelIso (SelfcorePhysicalIsSeedData V h x r parts) (SelfcorePhysicalIsSeedData W h2 x2 r2 parts) where
  forward := selfcorePhysicalIsSeedRelabel target labels h x r h2 x2 r2 rootRole markRole returnRole parts
  backward := selfcorePhysicalIsSeedRelabel source labels.symm h2 x2 r2 h x r
    ((congrArg labels.backward rootRole).symm.trans (labels.left_inverse h))
    ((congrArg labels.backward markRole).symm.trans (labels.left_inverse x))
    ((congrArg labels.backward returnRole).symm.trans (labels.left_inverse r)) parts
  left_inverse := by
    intro seed
    apply physicalSeedEquality
    · exact (selfcorePhysicalIsGraphLabels source target labels h x r h2 x2 r2 rootRole markRole returnRole).left_inverse seed.fst
    · intro a b same
      change seed.snd ⟨labels.backward (labels.forward a.val),_⟩=seed.snd b
      apply congrArg seed.snd
      exact Subtype.ext ((labels.left_inverse a.val).trans same)
  right_inverse := by
    intro seed
    apply physicalSeedEquality
    · exact (selfcorePhysicalIsGraphLabels source target labels h x r h2 x2 r2 rootRole markRole returnRole).right_inverse seed.fst
    · intro a b same
      change seed.snd ⟨labels.forward (labels.backward a.val),_⟩=seed.snd b
      apply congrArg seed.snd
      exact Subtype.ext ((labels.right_inverse a.val).trans same)

noncomputable def selfcoreArbitraryIsSeedActualReturnLabels {Q : Type} (vertices : FiniteListing Q)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) (parts : Nat) :
    LabelIso (SelfcorePhysicalIsSeedData Q h child r parts)
      (SelfcoreOriginalIsTaggedReturn
        (⟨h,returnDifferent⟩ : LevelReturnSurvivor Q r) ⟨child,Ne.symm returnNotChild⟩ parts) :=
  let survivors := subtypeListing vertices (fun a => a≠r)
  let root : LevelReturnSurvivor Q r := ⟨h,returnDifferent⟩
  let mark : LevelReturnSurvivor Q r := ⟨child,Ne.symm returnNotChild⟩
  let roles := selfcorePhysicalIsSeedLabels vertices (optionListing survivors) (levelReturnLabels r)
    h child r (some root) (some mark) none (level_return_encode_survivor r root)
    (level_return_encode_survivor r mark) (level_return_encode_return r) parts
  roles.trans (selfcoreLiteralIsSeedActualReturnLabels survivors root mark
    (fun same => childDifferent (congrArg Subtype.val same)) parts)

noncomputable def selfcorePinnedFinIsSeedLabels {Q : Type} (vertices : FiniteListing Q)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) (parts : Nat) :
    LabelIso (SelfcorePhysicalIsSeedData Q h child r parts)
      (SelfcorePhysicalIsSeedData
        (Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3))
        ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ parts) :=
  let n := (subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length
  let roles := selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild
  selfcorePhysicalIsSeedLabels vertices (finListing (n+3))
    (selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild)
    h child r ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ roles.1 roles.2.1 roles.2.2 parts

theorem selfcore_arbitrary_Is_seed_actual_return_BOTH_inverse_maps {Q : Type} (vertices : FiniteListing Q)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) (parts : Nat) :
    (∀ seed,(selfcoreArbitraryIsSeedActualReturnLabels vertices h child r childDifferent returnDifferent returnNotChild parts).backward
      ((selfcoreArbitraryIsSeedActualReturnLabels vertices h child r childDifferent returnDifferent returnNotChild parts).forward seed)=seed) ∧
    (∀ original,(selfcoreArbitraryIsSeedActualReturnLabels vertices h child r childDifferent returnDifferent returnNotChild parts).forward
      ((selfcoreArbitraryIsSeedActualReturnLabels vertices h child r childDifferent returnDifferent returnNotChild parts).backward original)=original) :=
  ⟨(selfcoreArbitraryIsSeedActualReturnLabels vertices h child r childDifferent returnDifferent returnNotChild parts).left_inverse,
    (selfcoreArbitraryIsSeedActualReturnLabels vertices h child r childDifferent returnDifferent returnNotChild parts).right_inverse⟩

theorem selfcore_pinned_Fin_Is_seed_BOTH_inverse_maps {Q : Type} (vertices : FiniteListing Q)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) (parts : Nat) :
    (∀ seed,(selfcorePinnedFinIsSeedLabels vertices h child r childDifferent returnDifferent returnNotChild parts).backward
      ((selfcorePinnedFinIsSeedLabels vertices h child r childDifferent returnDifferent returnNotChild parts).forward seed)=seed) ∧
    (∀ original,(selfcorePinnedFinIsSeedLabels vertices h child r childDifferent returnDifferent returnNotChild parts).forward
      ((selfcorePinnedFinIsSeedLabels vertices h child r childDifferent returnDifferent returnNotChild parts).backward original)=original) :=
  ⟨(selfcorePinnedFinIsSeedLabels vertices h child r childDifferent returnDifferent returnNotChild parts).left_inverse,
    (selfcorePinnedFinIsSeedLabels vertices h child r childDifferent returnDifferent returnNotChild parts).right_inverse⟩

theorem selfcore_arbitrary_Is_seed_actual_return_ENTIRE_literal_native_graph {Q : Type}
    (vertices : FiniteListing Q) (h child r : Q) (childDifferent : child≠h)
    (returnDifferent : h≠r) (returnNotChild : r≠child) (parts : Nat)
    (seed : SelfcorePhysicalIsSeedData Q h child r parts) :
    ((selfcoreArbitraryIsSeedActualReturnLabels vertices h child r childDifferent returnDifferent returnNotChild parts).forward seed).fst.val.graph.val=
      (selfcoreLiteralIsTerminalReturnGraph h child r childDifferent returnDifferent returnNotChild vertices seed.fst).graph.val := by
  funext a b
  change seed.fst.val.val.val (levelReturnDecode r a) (levelReturnDecode r b)=_
  exact propext ((levelMarkedReturnGraphIso
    (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild seed.fst)).symm.edge_iff a b).symm

theorem selfcore_arbitrary_Is_seed_actual_return_ALL_source_assignment_getters {Q : Type}
    (vertices : FiniteListing Q) (h child r : Q) (childDifferent : child≠h)
    (returnDifferent : h≠r) (returnNotChild : r≠child) (parts : Nat)
    (seed : SelfcorePhysicalIsSeedData Q h child r parts)
    (source : {a : Q // seed.fst.val.val.val a r}) :
  let returned := (selfcoreArbitraryIsSeedActualReturnLabels vertices h child r childDifferent returnDifferent returnNotChild parts).forward seed
  let bodyRow : LevelReturnSurvivor Q r := ⟨source.val,fun same =>
    seed.fst.val.val.property.2.2 r (Eq.mp (congrArg (fun a : Q => seed.fst.val.val.val a r) same) source.property)⟩
  returned.snd ⟨bodyRow,source.property⟩=seed.snd source := rfl

end ReducibleFlow.Formal

