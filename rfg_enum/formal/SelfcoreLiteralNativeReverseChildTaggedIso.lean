module
public import SelfcoreLiteralNativeStepTaggedInverse
public import SelfcoreCountedMNormalizedReturnRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcorePhysicalChildTaggedState {C : Type} (vertices : FiniteListing C)
    (point mark : C) (returned : SelfcoreTowerReturnGraph C point)
    (assignment : {a : C // returned.graph.val (some a) none} → Fin parts) : SelfcoreNativeChainState parts :=
  ⟨C,vertices,point,mark,returned,assignment⟩

section
variable {C : Type} (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (vertices : FiniteListing C) (point mark : C)
  (firstReturn secondReturn : SelfcoreTowerReturnGraph C point)
  (firstAssignment : {a : C // firstReturn.graph.val (some a) none} → Fin (remaining.length+2))
  (secondAssignment : {a : C // secondReturn.graph.val (some a) none} → Fin (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice level remaining
    (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment))
  (second : selfcoreLiteralNativeChainChoice level remaining
    (selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment))
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance level remaining (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment) first)
    (selfcoreLiteralNativeChainAdvance level remaining (selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment) second))
  (physical : ∀ a : Option (SelfcoreLiteralNativeStepBody level
      (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment)),iso.graph.forward a=a)

include physical in
theorem selfcore_literal_native_M_reverse_child_WHOLE_original_return_relation :
    firstReturn.graph.val=secondReturn.graph.val := by
  let fs := selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment
  let ss := selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment
  let fn := selfcoreLiteralNativeChainAdvance level remaining fs first
  let sn := selfcoreLiteralNativeChainAdvance level remaining ss second
  have actual : fn.returned.graph.val=sn.returned.graph.val := by
    funext a b
    apply propext
    have edge := iso.graph.edge_iff a b
    rw [physical a,physical b] at edge
    exact edge
  let region : Option (SelfcoreLiteralNativeStepBody level fs) → Prop :=
    fun a => Option.elim a False (fun v => selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩)
  let root : {a // region a} := ⟨some (selfcoreLiteralNativeChainOldEmbedding level remaining fs first point),rfl⟩
  have returns := congrArg (fun E => returnRelation E region root) actual
  let fi := selfcoreLiteralMOriginalNormalizedReturnGraphIso level remaining fs first
  let si := selfcoreLiteralMOriginalNormalizedReturnGraphIso level remaining ss second
  have coordinates : ∀ a : Option C,fi.forward a=si.forward a := by
    intro a
    cases a <;> rfl
  funext a b
  apply propext
  have cells := congrFun (congrFun returns (fi.forward a)) (fi.forward b)
  exact (fi.edge_iff a b).trans ((Iff.of_eq cells).trans (by
    rw [coordinates a,coordinates b]
    exact (si.edge_iff a b).symm))

include physical in
theorem selfcore_literal_native_M_reverse_child_ALL_original_minimum_tags
    (a : {a : C // firstReturn.graph.val (some a) none})
    (b : {a : C // secondReturn.graph.val (some a) none}) (same : a.val=b.val) :
    firstAssignment a=secondAssignment b := by
  let fs := selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment
  let ss := selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment
  let fn := selfcoreLiteralNativeChainAdvance level remaining fs first
  let sn := selfcoreLiteralNativeChainAdvance level remaining ss second
  let fe := selfcoreLiteralNativeChainOldEmbedding level remaining fs first
  let se := selfcoreLiteralNativeChainOldEmbedding level remaining ss second
  have embedded : fe a.val=se b.val := Subtype.ext (congrArg Sum.inr same)
  have points := (physical (some (fe a.val))).trans (congrArg some embedded)
  have pairEq : (iso.graph.forward (some (fe a.val)),iso.graph.forward none)=
      (some (se b.val),none) := Prod.ext points iso.fresh
  have edgeSame := congrArg (fun pair : Option (SelfcoreLiteralNativeStepBody level fs) ×
      Option (SelfcoreLiteralNativeStepBody level fs) => sn.returned.graph.val pair.1 pair.2)
    pairEq
  have shots := (iso.graph.edge_iff (some (fe a.val)) none).trans (Iff.of_eq edgeSame)
  have fp := selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit level remaining fs first a
  have sp := selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit level remaining ss second b
  by_cases shot : fn.returned.graph.val (some (fe a.val)) none
  · have other : sn.returned.graph.val (some (se b.val)) none := shots.mp shot
    have retainedFirst := fp.1.mp shot
    have retainedSecond := sp.1.mp other
    let fr : {v : fn.carrier // fn.returned.graph.val (some v) none} := ⟨fe a.val,shot⟩
    let sr : {v : sn.carrier // sn.returned.graph.val (some v) none} := ⟨se b.val,other⟩
    have moved := selfcore_return_iso_shooter_ALL_forward_physical_coordinates iso.graph iso.fresh fr
    have cells := (physical (some fr.val)).symm.trans moved
    have rowSame : (selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward fr=sr :=
      Subtype.ext ((Option.some.inj cells).symm.trans embedded)
    have minimum := iso.minimum fr
    rw [rowSame] at minimum
    have ft := selfcore_literal_M_retained_ORIGINAL_physical_shooter_tag_value_exact level remaining fs first ⟨a,retainedFirst⟩
    have st := selfcore_literal_M_retained_ORIGINAL_physical_shooter_tag_value_exact level remaining ss second ⟨b,retainedSecond⟩
    apply Fin.ext
    exact ft.symm.trans ((congrArg Fin.val minimum.symm).trans st)
  · have absent : ¬ sn.returned.graph.val (some (se b.val)) none := fun edge => shot (shots.mpr edge)
    apply Fin.ext
    exact (fp.2.1.mpr shot).trans (sp.2.1.mpr absent).symm

include physical in
noncomputable def selfcoreLiteralNativeMReverseChildGraphIso :
    GraphIso firstReturn.graph.val secondReturn.graph.val := by
  have same := selfcore_literal_native_M_reverse_child_WHOLE_original_return_relation level remaining vertices point mark
    firstReturn secondReturn firstAssignment secondAssignment first second iso physical
  exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun a b => Iff.of_eq (congrFun (congrFun same a) b)⟩

include physical in
noncomputable def selfcoreLiteralNativeMReverseChildTaggedIso :
    SelfcoreNativeChainStateIso
      (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment)
      (selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment) := by
  let graph := selfcoreLiteralNativeMReverseChildGraphIso level remaining vertices point mark
    firstReturn secondReturn firstAssignment secondAssignment first second iso physical
  have fresh : graph.forward none=none := rfl
  refine ⟨graph,fresh,rfl,rfl,?_⟩
  intro a
  let b := (selfcoreReturnIsoShooterLabels graph fresh).forward a
  have coordinate := selfcore_return_iso_shooter_ALL_forward_physical_coordinates graph fresh a
  have same : a.val=b.val := Option.some.inj coordinate
  exact (selfcore_literal_native_M_reverse_child_ALL_original_minimum_tags level remaining vertices point mark
    firstReturn secondReturn firstAssignment secondAssignment first second iso physical a b same).symm

end
end ReducibleFlow.Formal

