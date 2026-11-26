module
public import SelfcoreLiteralNativeReverseStateEquality

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

public def stateEqualityIso {parts : Nat} (first second : SelfcoreNativeChainState parts)
    (same : first=second) : SelfcoreNativeChainStateIso first second := by
  cases same
  let graph : GraphIso first.returned.graph.val first.returned.graph.val :=
    ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩
  have fresh : graph.forward none=none := rfl
  refine ⟨graph,fresh,rfl,rfl,?_⟩
  intro a
  have coordinates := selfcore_return_iso_shooter_ALL_forward_physical_coordinates graph fresh a
  have same : (selfcoreReturnIsoShooterLabels graph fresh).forward a=a :=
    Subtype.ext (Option.some.inj coordinates).symm
  rw [same]

public theorem stateEqualityIsoPhysical {parts : Nat} (first second : SelfcoreNativeChainState parts)
    (same : first=second) : ∀ a,HEq ((stateEqualityIso first second same).graph.forward a) a := by
  cases same
  intro a
  rfl

public theorem portPrivate_SelfcoreLiteralNativeWholeCodeInjectivity_returnGraphEquality {C : Type} (point : C)
    (first second : SelfcoreTowerReturnGraph C point) (same : first.graph.val=second.graph.val) : first=second := by
  cases first with
  | mk fg fs fr =>
    cases second with
    | mk sg ss sr =>
      have graphs : fg=sg := Subtype.ext same
      cases graphs
      rfl

public theorem physicalTaggedStateEquality {C : Type} {parts : Nat} (vertices : FiniteListing C)
    (point mark : C) (firstReturn secondReturn : SelfcoreTowerReturnGraph C point)
    (firstAssignment : {a : C // firstReturn.graph.val (some a) none} → Fin parts)
    (secondAssignment : {a : C // secondReturn.graph.val (some a) none} → Fin parts)
    (iso : SelfcoreNativeChainStateIso
      (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment)
      (selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment))
    (physical : ∀ a,HEq (iso.graph.forward a) a) :
    selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment=
      selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment := by
  have relation : firstReturn.graph.val=secondReturn.graph.val := by
    funext a b
    apply propext
    have edges := iso.graph.edge_iff a b
    rw [eq_of_heq (physical a),eq_of_heq (physical b)] at edges
    exact edges
  have graphSame := portPrivate_SelfcoreLiteralNativeWholeCodeInjectivity_returnGraphEquality point firstReturn secondReturn relation
  cases graphSame
  have assignments : firstAssignment=secondAssignment := by
    funext a
    have moved := selfcore_return_iso_shooter_ALL_forward_physical_coordinates iso.graph iso.fresh a
    have coordinates := (eq_of_heq (physical (some a.val))).symm.trans moved
    have rowSame : (selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward a=a :=
      Subtype.ext (Option.some.inj coordinates).symm
    have minimum := iso.minimum a
    rw [rowSame] at minimum
    exact minimum.symm
  cases assignments
  rfl

public theorem chainCodeHEq {level : SelfcoreLiteralMLevel} {remaining : List SelfcoreLiteralMLevel}
    (fs ss : SelfcoreNativeChainState (remaining.length+2)) (same : fs=ss)
    (first : SelfcoreLiteralNativeChainCode (level::remaining) fs)
    (second : SelfcoreLiteralNativeChainCode (level::remaining) ss)
    (heads : HEq first.fst second.fst) (tails : HEq first.snd second.snd) : HEq first second := by
  cases same
  apply heq_of_eq
  apply Sigma.ext (eq_of_heq heads)
  exact tails

theorem selfcore_literal_WHOLE_native_chain_fixed_physical_frame_input_and_code_injective
    (levels : List SelfcoreLiteralMLevel) :
    ∀ {C : Type} (vertices : FiniteListing C) (point mark : C)
      (firstReturn secondReturn : SelfcoreTowerReturnGraph C point)
      (firstAssignment : {a : C // firstReturn.graph.val (some a) none} → Fin (levels.length+1))
      (secondAssignment : {a : C // secondReturn.graph.val (some a) none} → Fin (levels.length+1))
      (first : SelfcoreLiteralNativeChainCode levels (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment))
      (second : SelfcoreLiteralNativeChainCode levels (selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment))
      (iso : SelfcoreNativeChainStateIso
        (selfcoreLiteralNativeChainProduce levels (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment) first)
        (selfcoreLiteralNativeChainProduce levels (selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment) second)),
      (∀ a,HEq (iso.graph.forward a) a) →
      selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment=
        selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment ∧ HEq first second := by
  induction levels with
  | nil =>
    intro C vertices point mark fr sr fa sa first second iso physical
    have states := physicalTaggedStateEquality vertices point mark fr sr fa sa iso physical
    refine ⟨states,?_⟩
    change HEq (first : Unit) (second : Unit)
    cases first
    cases second
    rfl
  | cons level remaining ih =>
    intro C vertices point mark fr sr fa sa first second iso physical
    let fs := selfcorePhysicalChildTaggedState vertices point mark fr fa
    let ss := selfcorePhysicalChildTaggedState vertices point mark sr sa
    let fn := selfcoreLiteralNativeChainAdvance level remaining fs first.fst
    let sn := selfcoreLiteralNativeChainAdvance level remaining ss second.fst
    have recursive := ih fn.vertices fn.point fn.mark fn.returned sn.returned fn.assignment sn.assignment first.snd second.snd iso physical
    let nextIso := stateEqualityIso fn sn recursive.1
    have nextPhysical : ∀ a : Option (SelfcoreLiteralNativeStepBody level fs),nextIso.graph.forward a=a :=
      fun a => eq_of_heq (stateEqualityIsoPhysical fn sn recursive.1 a)
    have recovered := selfcore_literal_native_M_reverse_actual_input_state_AND_literal_choice_equal
      level remaining vertices point mark fr sr fa sa first.fst second.fst nextIso nextPhysical
    refine ⟨recovered.1,?_⟩
    exact chainCodeHEq fs ss recovered.1 first second recovered.2 recursive.2

theorem selfcore_literal_WHOLE_native_chain_fixed_seed_actual_code_injective
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (first second : SelfcoreLiteralNativeChainCode levels state)
    (iso : SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainProduce levels state first)
      (selfcoreLiteralNativeChainProduce levels state second))
    (physical : ∀ a,HEq (iso.graph.forward a) a) : first=second :=
  eq_of_heq (selfcore_literal_WHOLE_native_chain_fixed_physical_frame_input_and_code_injective levels
    state.vertices state.point state.mark state.returned state.returned state.assignment state.assignment first second iso physical).2

end ReducibleFlow.Formal

