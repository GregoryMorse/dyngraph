module
public import SelfcorePhysicalIsSeedNormalization
public import SelfcoreMSourceIncidenceLabels

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcorePhysicalAGraphRelabel {V W : Type} (target : FiniteListing W)
    (labels : LabelIso V W) (h child : V) (h2 child2 : W)
    (rootRole : labels.forward h=h2) (childRole : labels.forward child=child2)
    (primitive : FlatMarkedWholeValidGraph V h child) : FlatMarkedWholeValidGraph W h2 child2 := by
  let E := fun a b : W => primitive.val.val (labels.backward a) (labels.backward b)
  let iso : GraphIso primitive.val.val E := {
    forward := labels.forward
    backward := labels.backward
    left_inverse := labels.left_inverse
    right_inverse := labels.right_inverse
    edge_iff := by intro a b; change _ ↔ primitive.val.val _ _; rw [labels.left_inverse,labels.left_inverse] }
  have strong := graph_iso_strong iso primitive.val.property.1
  have flat := graph_iso_acyclic (iso.deleted h) primitive.val.property.2.1
  change Acyclic (deleteVertex E (labels.forward h)) at flat
  rw [rootRole] at flat
  have valid := iso_hu iso (collapse_hu primitive.property)
  change HUreducible E (labels.forward child) at valid
  rw [childRole] at valid
  exact ⟨⟨E,strong,flat,fun a => primitive.val.property.2.2 (labels.backward a)⟩,
    (finite_collapse_iff_hu target.elements target.complete (strong child2)).mpr valid⟩

noncomputable def selfcorePhysicalAGraphLabels {V W : Type} (source : FiniteListing V)
    (target : FiniteListing W) (labels : LabelIso V W) (h child : V) (h2 child2 : W)
    (rootRole : labels.forward h=h2) (childRole : labels.forward child=child2) :
    LabelIso (FlatMarkedWholeValidGraph V h child) (FlatMarkedWholeValidGraph W h2 child2) where
  forward := selfcorePhysicalAGraphRelabel target labels h child h2 child2 rootRole childRole
  backward := selfcorePhysicalAGraphRelabel source labels.symm h2 child2 h child
    ((congrArg labels.backward rootRole).symm.trans (labels.left_inverse h))
    ((congrArg labels.backward childRole).symm.trans (labels.left_inverse child))
  left_inverse := by
    intro graph
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    change graph.val.val (labels.backward (labels.forward a)) (labels.backward (labels.forward b))=graph.val.val a b
    rw [labels.left_inverse,labels.left_inverse]
  right_inverse := by
    intro graph
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    change graph.val.val (labels.forward (labels.backward a)) (labels.forward (labels.backward b))=graph.val.val a b
    rw [labels.right_inverse,labels.right_inverse]

noncomputable def selfcoreASourcePinnedFinLabels {Q : Type} (vertices : FiniteListing Q)
    (h child : Q) (different : child≠h) :
    LabelIso Q (Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child)).elements.length+2)) := by
  let ordinary := subtypeListing vertices (fun a => a≠h ∧ a≠child)
  let labels := listingLabelIso ordinary
  let forward := fun a : Q =>
    if atRoot : a=h then (⟨0,by omega⟩ : Fin (ordinary.elements.length+2)) else
    if atChild : a=child then ⟨1,by omega⟩ else
      ⟨(labels.forward ⟨a,atRoot,atChild⟩).val+2,by have bound := (labels.forward ⟨a,atRoot,atChild⟩).isLt; omega⟩
  let backward := fun a : Fin (ordinary.elements.length+2) =>
    if zero : a.val=0 then h else if one : a.val=1 then child else
      (labels.backward ⟨a.val-2,by have bound : a.val<ordinary.elements.length+2 := a.isLt; omega⟩).val
  refine ⟨forward,backward,?_,?_⟩
  · intro a
    by_cases atRoot : a=h
    · subst a; simp [forward,backward]
    · by_cases atChild : a=child
      · subst a; simp [forward,backward,atRoot]
      · let point : {a : Q // a≠h ∧ a≠child} := ⟨a,atRoot,atChild⟩
        have nonzero : (labels.forward point).val+2≠0 := by omega
        have notOne : (labels.forward point).val+2≠1 := by omega
        simp only [forward,dite_eq_right atRoot,dite_eq_right atChild]
        change backward ⟨(labels.forward point).val+2,_⟩=a
        simp only [backward,dite_eq_right nonzero,dite_eq_right notOne]
        have same : (⟨(labels.forward point).val+2-2,by have bound := (labels.forward point).isLt; omega⟩ : Fin ordinary.elements.length)=labels.forward point := by
          apply Fin.ext
          change (labels.forward point).val+2-2=(labels.forward point).val
          omega
        rw [same,labels.left_inverse]
  · intro a
    have bound : a.val<ordinary.elements.length+2 := a.isLt
    by_cases zero : a.val=0
    · simp only [backward,dite_eq_left zero,forward,dite_eq_left rfl]
      exact Fin.ext zero.symm
    · by_cases one : a.val=1
      · simp only [backward,dite_eq_right zero,dite_eq_left one,forward,dite_eq_right different]
        exact Fin.ext one.symm
      · let index : Fin ordinary.elements.length := ⟨a.val-2,by omega⟩
        let point := labels.backward index
        simp only [backward,dite_eq_right zero,dite_eq_right one]
        change forward point.val=a
        simp only [forward,dite_eq_right point.property.1,dite_eq_right point.property.2]
        apply Fin.ext
        have recovered := congrArg Fin.val (labels.right_inverse index)
        change (labels.forward point).val=a.val-2 at recovered
        change (labels.forward point).val+2=a.val
        omega

theorem selfcore_A_source_pinned_Fin_ALL_role_coordinates {Q : Type} (vertices : FiniteListing Q)
    (h child : Q) (different : child≠h) :
    (selfcoreASourcePinnedFinLabels vertices h child different).forward h=⟨0,by omega⟩ ∧
    (selfcoreASourcePinnedFinLabels vertices h child different).forward child=⟨1,by omega⟩ := by
  constructor
  · simp [selfcoreASourcePinnedFinLabels]
  · simp [selfcoreASourcePinnedFinLabels,different]

noncomputable def selfcoreASourcePinnedFinGraphLabels {Q : Type} (vertices : FiniteListing Q)
    (h child : Q) (different : child≠h) :
    LabelIso (FlatMarkedWholeValidGraph Q h child)
      (FlatMarkedWholeValidGraph
        (Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child)).elements.length+2))
        ⟨0,by omega⟩ ⟨1,by omega⟩) :=
  selfcorePhysicalAGraphLabels vertices (finListing _) (selfcoreASourcePinnedFinLabels vertices h child different)
    h child _ _ (selfcore_A_source_pinned_Fin_ALL_role_coordinates vertices h child different).1
    (selfcore_A_source_pinned_Fin_ALL_role_coordinates vertices h child different).2

theorem selfcore_A_source_pinned_Fin_WHOLE_physical_arity {Q : Type} (vertices : FiniteListing Q)
    (h child : Q) (different : child≠h) :
    vertices.elements.length=(subtypeListing vertices (fun a => a≠h ∧ a≠child)).elements.length+2 := by
  let labels := selfcoreASourcePinnedFinLabels vertices h child different
  exact (bijection_listing_length vertices (finListing _) labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (fin_listing_length _)

section
variable {Q : Type} (vertices : FiniteListing Q) (h child : Q) (different : child≠h)
  (primitive : FlatMarkedWholeValidGraph Q h child)

noncomputable def selfcoreASourcePinnedPhysicalTargetLabels :
    LabelIso (SelfcoreTowerExitTarget primitive.val.val none child)
      (SelfcoreTowerExitTarget ((selfcoreASourcePinnedFinGraphLabels vertices h child different).forward primitive).val.val
        none ⟨1,by omega⟩) := by
  let labels := selfcoreASourcePinnedFinLabels vertices h child different
  have role := (selfcore_A_source_pinned_Fin_ALL_role_coordinates vertices h child different).2
  have back : labels.backward ⟨1,by omega⟩=child :=
    (congrArg labels.backward role).symm.trans (labels.left_inverse child)
  refine markedSubtypeLabels labels _ _ ?_
  intro a
  change (primitive.val.val (labels.backward ⟨1,by omega⟩) (labels.backward (labels.forward a)) ∧
    none≠some (labels.forward a)) ↔ primitive.val.val child a ∧ none≠some a
  rw [back,labels.left_inverse]
  simp

theorem selfcore_A_source_pinned_Fin_actual_parent_degree_exact :
    selectionSize vertices.elements (fun a => primitive.val.val child a)=
      selectionSize (finListing ((subtypeListing vertices (fun a => a≠h ∧ a≠child)).elements.length+2)).elements
        (fun a => ((selfcoreASourcePinnedFinGraphLabels vertices h child different).forward primitive).val.val ⟨1,by omega⟩ a) := by
  let labels := selfcoreASourcePinnedFinLabels vertices h child different
  have role := (selfcore_A_source_pinned_Fin_ALL_role_coordinates vertices h child different).2
  have back : labels.backward ⟨1,by omega⟩=child :=
    (congrArg labels.backward role).symm.trans (labels.left_inverse child)
  apply selection_size_marked_relabel vertices (finListing _) labels
  intro a
  change primitive.val.val (labels.backward ⟨1,by omega⟩) (labels.backward (labels.forward a)) ↔ _
  rw [back,labels.left_inverse]

noncomputable def selfcoreASourcePinnedTargetCoordinates :
    LabelIso (Fin (selectionSize vertices.elements (fun a => primitive.val.val child a)))
      (Fin (selectionSize (finListing ((subtypeListing vertices (fun a => a≠h ∧ a≠child)).elements.length+2)).elements
        (fun a => ((selfcoreASourcePinnedFinGraphLabels vertices h child different).forward primitive).val.val ⟨1,by omega⟩ a))) :=
  (selfcorePrimitiveAOutgoingTargetLabels vertices primitive.val.val child).trans
    ((selfcoreASourcePinnedPhysicalTargetLabels vertices h child different primitive).trans
      (selfcorePrimitiveAOutgoingTargetLabels (finListing _)
        ((selfcoreASourcePinnedFinGraphLabels vertices h child different).forward primitive).val.val ⟨1,by omega⟩).symm)

theorem selfcore_A_source_pinned_Fin_FULL_primitive_ALL_edges (a b : Q) :
    ((selfcoreASourcePinnedFinGraphLabels vertices h child different).forward primitive).val.val
      ((selfcoreASourcePinnedFinLabels vertices h child different).forward a)
      ((selfcoreASourcePinnedFinLabels vertices h child different).forward b) ↔ primitive.val.val a b := by
  change primitive.val.val
    ((selfcoreASourcePinnedFinLabels vertices h child different).backward
      ((selfcoreASourcePinnedFinLabels vertices h child different).forward a))
    ((selfcoreASourcePinnedFinLabels vertices h child different).backward
      ((selfcoreASourcePinnedFinLabels vertices h child different).forward b)) ↔ _
  rw [LabelIso.left_inverse,LabelIso.left_inverse]

theorem selfcore_A_source_pinned_target_ALL_physical_coordinates
    (target : Fin (selectionSize vertices.elements (fun a => primitive.val.val child a))) :
    ((selfcorePrimitiveAOutgoingTargetLabels (finListing _)
      ((selfcoreASourcePinnedFinGraphLabels vertices h child different).forward primitive).val.val ⟨1,by omega⟩).forward
      ((selfcoreASourcePinnedTargetCoordinates vertices h child different primitive).forward target)).val=
    (selfcoreASourcePinnedFinLabels vertices h child different).forward
      ((selfcorePrimitiveAOutgoingTargetLabels vertices primitive.val.val child).forward target).val := by
  simp only [selfcoreASourcePinnedTargetCoordinates,LabelIso.trans,LabelIso.symm]
  rw [LabelIso.right_inverse]
  rfl

end

noncomputable def SelfcorePhysicalAPrimitiveMatrixCode {Q C : Type}
    (vertices : FiniteListing Q) (h child : Q) :=
  (primitive : FlatMarkedWholeValidGraph Q h child) ×
    ExitLiftEdges (Fin (selectionSize vertices.elements (fun a => primitive.val.val child a))) C (fun _ => True)

noncomputable def selfcoreASourcePinnedPrimitiveMatrixLabels {Q C : Type}
    (vertices : FiniteListing Q) (h child : Q) (different : child≠h) :
    LabelIso (SelfcorePhysicalAPrimitiveMatrixCode (C := C) vertices h child)
      (SelfcorePhysicalAPrimitiveMatrixCode (C := C)
        (finListing ((subtypeListing vertices (fun a => a≠h ∧ a≠child)).elements.length+2)) ⟨0,by omega⟩ ⟨1,by omega⟩) := by
  let graphs := selfcoreASourcePinnedFinGraphLabels vertices h child different
  let fiber := fun primitive => selfcoreMSourceIncidenceTargetLabels
    (selfcoreASourcePinnedTargetCoordinates vertices h child different primitive) (fun _ : C => True)
  exact (sigmaFiberwiseLabels _ _ fiber).trans
    (dependentSigmaReindexLabels graphs (fun primitive =>
      ExitLiftEdges (Fin (selectionSize (finListing _).elements (fun a => primitive.val.val ⟨1,by omega⟩ a))) C (fun _ => True)))

theorem selfcore_A_source_pinned_primitive_matrix_BOTH_inverse_maps {Q C : Type}
    (vertices : FiniteListing Q) (h child : Q) (different : child≠h) :
    (∀ code,(selfcoreASourcePinnedPrimitiveMatrixLabels (C := C) vertices h child different).backward
      ((selfcoreASourcePinnedPrimitiveMatrixLabels vertices h child different).forward code)=code) ∧
    (∀ code,(selfcoreASourcePinnedPrimitiveMatrixLabels (C := C) vertices h child different).forward
      ((selfcoreASourcePinnedPrimitiveMatrixLabels vertices h child different).backward code)=code) :=
  ⟨(selfcoreASourcePinnedPrimitiveMatrixLabels vertices h child different).left_inverse,
    (selfcoreASourcePinnedPrimitiveMatrixLabels vertices h child different).right_inverse⟩

theorem selfcore_A_source_pinned_primitive_matrix_ALL_physical_cells {Q C : Type}
    (vertices : FiniteListing Q) (h child : Q) (different : child≠h)
    (code : SelfcorePhysicalAPrimitiveMatrixCode (C := C) vertices h child) (source : C)
    (target : Fin (selectionSize vertices.elements (fun a => code.fst.val.val child a))) :
    ((selfcoreASourcePinnedPrimitiveMatrixLabels vertices h child different).forward code).snd.val source
      ((selfcoreASourcePinnedTargetCoordinates vertices h child different code.fst).forward target) ↔
      code.snd.val source target := by
  change ((selfcoreMSourceIncidenceTargetLabels
    (selfcoreASourcePinnedTargetCoordinates vertices h child different code.fst) (fun _ : C => True)).forward code.snd).val source _ ↔ _
  exact selfcore_M_source_incidence_ALL_child_target_cells _ _ code.snd source target

end ReducibleFlow.Formal

