module
public import SelfcoreLiteralWholeInitialMinimumRecovery
public import SelfcoreLiteralFSSeedInverse
public import SelfcoreLiteralIsSeedInverse

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreNativeRecoveredFSData {parts : Nat}
    (state : SelfcoreNativeChainState parts) (atEntry : state.mark=state.point)
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point)) :
    SelfcoreLiteralFSSeedData state.point parts :=
  (selfcoreLiteralFSSeedActualReturnLabels state.vertices state.point parts).backward
    ⟨⟨state.returned,flat⟩,state.assignment⟩

theorem selfcore_native_recovered_FS_ENTIRE_data_roundtrip {parts : Nat}
    (state : SelfcoreNativeChainState parts) (atEntry : state.mark=state.point)
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point)) :
    (selfcoreLiteralFSSeedActualReturnLabels state.vertices state.point parts).forward
      (selfcoreNativeRecoveredFSData state atEntry flat)=⟨⟨state.returned,flat⟩,state.assignment⟩ :=
  (selfcoreLiteralFSSeedActualReturnLabels state.vertices state.point parts).right_inverse _

noncomputable def selfcoreNativeMinimumIsoFSBodyGraphIso {firstParts secondParts : Nat}
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (firstAtEntry : first.mark=first.point) (secondAtEntry : second.mark=second.point)
    (firstFlat : Acyclic (deleteVertex (fun a b => first.returned.graph.val (some a) (some b)) first.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => second.returned.graph.val (some a) (some b)) second.point))
    (iso : SelfcoreNativeChainMinimumIso first second) :
    GraphIso (selfcoreNativeRecoveredFSData first firstAtEntry firstFlat).fst.val
      (selfcoreNativeRecoveredFSData second secondAtEntry secondFlat).fst.val := by
  let labels := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩
  intro a b
  have edges := iso.graph.edge_iff (some a) (some b)
  rw [selfcore_return_iso_WHOLE_body_ALL_forward_coordinates,
    selfcore_return_iso_WHOLE_body_ALL_forward_coordinates] at edges
  exact edges

theorem selfcore_native_minimum_iso_FS_ALL_selected_source_cells {firstParts secondParts : Nat}
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (firstAtEntry : first.mark=first.point) (secondAtEntry : second.mark=second.point)
    (firstFlat : Acyclic (deleteVertex (fun a b => first.returned.graph.val (some a) (some b)) first.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => second.returned.graph.val (some a) (some b)) second.point))
    (iso : SelfcoreNativeChainMinimumIso first second) (a : first.carrier) :
    (selfcoreNativeRecoveredFSData first firstAtEntry firstFlat).snd.fst.val a ↔
      (selfcoreNativeRecoveredFSData second secondAtEntry secondFlat).snd.fst.val
        ((selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward a) := by
  have edges := iso.graph.edge_iff (some a) none
  rw [selfcore_return_iso_WHOLE_body_ALL_forward_coordinates,iso.fresh] at edges
  exact edges

theorem selfcore_native_minimum_iso_FS_ALL_initial_assignment_values {firstParts secondParts : Nat}
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (firstAtEntry : first.mark=first.point) (secondAtEntry : second.mark=second.point)
    (firstFlat : Acyclic (deleteVertex (fun a b => first.returned.graph.val (some a) (some b)) first.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => second.returned.graph.val (some a) (some b)) second.point))
    (iso : SelfcoreNativeChainMinimumIso first second)
    (a : {a : first.carrier // first.returned.graph.val (some a) none}) :
    ((selfcoreNativeRecoveredFSData second secondAtEntry secondFlat).snd.snd
      ((selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward a)).val=
      ((selfcoreNativeRecoveredFSData first firstAtEntry firstFlat).snd.snd a).val := iso.minimum a

theorem selfcore_native_minimum_iso_FS_ALL_initial_assignment_Fin {firstParts secondParts : Nat}
    (sizes : firstParts=secondParts)
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (firstAtEntry : first.mark=first.point) (secondAtEntry : second.mark=second.point)
    (firstFlat : Acyclic (deleteVertex (fun a b => first.returned.graph.val (some a) (some b)) first.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => second.returned.graph.val (some a) (some b)) second.point))
    (iso : SelfcoreNativeChainMinimumIso first second)
    (a : {a : first.carrier // first.returned.graph.val (some a) none}) :
    Fin.cast sizes.symm ((selfcoreNativeRecoveredFSData second secondAtEntry secondFlat).snd.snd
      ((selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward a))=
      (selfcoreNativeRecoveredFSData first firstAtEntry firstFlat).snd.snd a := by
  apply Fin.ext
  exact iso.minimum a

theorem selfcore_native_minimum_iso_actual_Is_validity_iff {firstParts secondParts : Nat}
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (iso : SelfcoreNativeChainMinimumIso first second) :
    T1T2Collapse first.returned.graph.val (some first.mark) ↔
      T1T2Collapse second.returned.graph.val (some second.mark) := by
  have validity := finite_graph_iso_collapse_iff (optionListing first.vertices) (optionListing second.vertices)
    iso.graph (some first.mark) (first.returned.graph.property.1 (some first.mark))
  rw [iso.mark] at validity
  exact validity

noncomputable def selfcoreNativeRecoveredIsData {parts : Nat}
    (state : SelfcoreNativeChainState parts) (different : state.mark≠state.point)
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) :
    SelfcoreLiteralIsSeedData state.point state.mark parts :=
  (selfcoreLiteralIsSeedActualReturnLabels state.vertices state.point state.mark different parts).backward
    ⟨⟨state.returned,flat,valid⟩,state.assignment⟩

theorem selfcore_native_recovered_Is_ENTIRE_data_roundtrip {parts : Nat}
    (state : SelfcoreNativeChainState parts) (different : state.mark≠state.point)
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) :
    (selfcoreLiteralIsSeedActualReturnLabels state.vertices state.point state.mark different parts).forward
      (selfcoreNativeRecoveredIsData state different flat valid)=⟨⟨state.returned,flat,valid⟩,state.assignment⟩ :=
  (selfcoreLiteralIsSeedActualReturnLabels state.vertices state.point state.mark different parts).right_inverse _

noncomputable def selfcoreNativeMinimumIsoIsPrimitiveGraphIso {firstParts secondParts : Nat}
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (firstDifferent : first.mark≠first.point) (secondDifferent : second.mark≠second.point)
    (firstFlat : Acyclic (deleteVertex (fun a b => first.returned.graph.val (some a) (some b)) first.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => second.returned.graph.val (some a) (some b)) second.point))
    (firstValid : T1T2Collapse first.returned.graph.val (some first.mark))
    (secondValid : T1T2Collapse second.returned.graph.val (some second.mark))
    (iso : SelfcoreNativeChainMinimumIso first second) :
    GraphIso (selfcoreNativeRecoveredIsData first firstDifferent firstFlat firstValid).fst.val.val.val
      (selfcoreNativeRecoveredIsData second secondDifferent secondFlat secondValid).fst.val.val.val := iso.graph

theorem selfcore_native_minimum_iso_Is_ALL_initial_assignment_values {firstParts secondParts : Nat}
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (firstDifferent : first.mark≠first.point) (secondDifferent : second.mark≠second.point)
    (firstFlat : Acyclic (deleteVertex (fun a b => first.returned.graph.val (some a) (some b)) first.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => second.returned.graph.val (some a) (some b)) second.point))
    (firstValid : T1T2Collapse first.returned.graph.val (some first.mark))
    (secondValid : T1T2Collapse second.returned.graph.val (some second.mark))
    (iso : SelfcoreNativeChainMinimumIso first second)
    (a : {a : first.carrier // first.returned.graph.val (some a) none}) :
    ((selfcoreNativeRecoveredIsData second secondDifferent secondFlat secondValid).snd
      ⟨some ((selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward a).val,
        ((selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward a).property⟩).val=
      ((selfcoreNativeRecoveredIsData first firstDifferent firstFlat firstValid).snd ⟨some a.val,a.property⟩).val := iso.minimum a

theorem selfcore_native_minimum_iso_Is_ALL_initial_assignment_Fin {firstParts secondParts : Nat}
    (sizes : firstParts=secondParts)
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (firstDifferent : first.mark≠first.point) (secondDifferent : second.mark≠second.point)
    (firstFlat : Acyclic (deleteVertex (fun a b => first.returned.graph.val (some a) (some b)) first.point))
    (secondFlat : Acyclic (deleteVertex (fun a b => second.returned.graph.val (some a) (some b)) second.point))
    (firstValid : T1T2Collapse first.returned.graph.val (some first.mark))
    (secondValid : T1T2Collapse second.returned.graph.val (some second.mark))
    (iso : SelfcoreNativeChainMinimumIso first second)
    (a : {a : first.carrier // first.returned.graph.val (some a) none}) :
    Fin.cast sizes.symm ((selfcoreNativeRecoveredIsData second secondDifferent secondFlat secondValid).snd
      ⟨some ((selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward a).val,
        ((selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward a).property⟩)=
      (selfcoreNativeRecoveredIsData first firstDifferent firstFlat firstValid).snd ⟨some a.val,a.property⟩ := by
  apply Fin.ext
  exact iso.minimum a

end ReducibleFlow.Formal

