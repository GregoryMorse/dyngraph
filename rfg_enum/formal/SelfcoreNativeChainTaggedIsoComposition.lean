module
public import SelfcoreLiteralNativeAdvanceChildTransport

@[expose] public section

/-! Composition of exact tagged-state transports through every literal
native M step; no per-step graph correctness hypothesis is stored in codes. -/
namespace ReducibleFlow.Formal
open Classical

structure SelfcoreNativeChainStateIso {parts : Nat}
    (first second : SelfcoreNativeChainState parts) where
  graph : GraphIso first.returned.graph.val second.returned.graph.val
  fresh : graph.forward none=none
  root : graph.forward (some first.point)=some second.point
  mark : graph.forward (some first.mark)=some second.mark
  minimum : ∀ a,second.assignment ((selfcoreReturnIsoShooterLabels graph fresh).forward a)=first.assignment a

theorem selfcore_native_chain_state_iso_canonical_child_exact
    (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2))
    (iso : SelfcoreNativeChainStateIso first second) :
    selfcoreNativeChainRelabeledChild remaining first second.vertices second.point second.returned iso.graph iso.fresh=second := by
  have markEq : (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward first.mark=second.mark := by
    have coordinates := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso.graph iso.fresh first.mark
    exact Option.some.inj (coordinates.symm.trans iso.mark)
  have assignmentEq : (fun a => first.assignment ((selfcoreReturnIsoShooterLabels iso.graph iso.fresh).backward a))=second.assignment := by
    funext a
    have minimum := iso.minimum ((selfcoreReturnIsoShooterLabels iso.graph iso.fresh).backward a)
    rw [LabelIso.right_inverse] at minimum
    exact minimum.symm
  cases second with
  | mk carrier vertices point mark returned assignment =>
    dsimp only [selfcoreNativeChainRelabeledChild] at *
    rw [markEq,assignmentEq]

public def choiceCastLabels (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2)) (same : first=second) :
    LabelIso (selfcoreLiteralNativeChainChoice level remaining first)
      (selfcoreLiteralNativeChainChoice level remaining second) := by
  cases same
  exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩

public def advanceCastTransport (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (old : SelfcoreNativeChainState (remaining.length+1))
    (first second : SelfcoreNativeChainState (remaining.length+2)) (same : first=second)
    (choice : selfcoreLiteralNativeChainChoice level remaining first)
    (transport : SelfcoreNativeChainStateIso old (selfcoreLiteralNativeChainAdvance level remaining first choice)) :
    SelfcoreNativeChainStateIso old (selfcoreLiteralNativeChainAdvance level remaining second
      ((choiceCastLabels level remaining first second same).forward choice)) := by
  cases same
  exact transport

noncomputable def selfcoreNativeChainIsoChoiceLabels
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2))
    (iso : SelfcoreNativeChainStateIso first second) :
    LabelIso (selfcoreLiteralNativeChainChoice level remaining first)
      (selfcoreLiteralNativeChainChoice level remaining second) :=
  (selfcoreNativeChainRelabeledChoiceLabels level remaining first second.vertices second.point second.returned iso.graph iso.fresh).trans
    (choiceCastLabels level remaining
      (selfcoreNativeChainRelabeledChild remaining first second.vertices second.point second.returned iso.graph iso.fresh)
      second (selfcore_native_chain_state_iso_canonical_child_exact remaining first second iso))

noncomputable def selfcoreNativeChainIsoAdvance
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2))
    (iso : SelfcoreNativeChainStateIso first second)
    (choice : selfcoreLiteralNativeChainChoice level remaining first) :
    SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainAdvance level remaining first choice)
      (selfcoreLiteralNativeChainAdvance level remaining second
        ((selfcoreNativeChainIsoChoiceLabels level remaining first second iso).forward choice)) := by
  have same := selfcore_native_chain_state_iso_canonical_child_exact remaining first second iso
  let labels := selfcoreNativeChainRelabeledChoiceLabels level remaining first second.vertices second.point second.returned iso.graph iso.fresh
  let old := selfcoreLiteralNativeChainAdvance level remaining first choice
  let new := selfcoreLiteralNativeChainAdvance level remaining
    (selfcoreNativeChainRelabeledChild remaining first second.vertices second.point second.returned iso.graph iso.fresh)
    (labels.forward choice)
  have transport : SelfcoreNativeChainStateIso old new :=
    ⟨selfcoreNativeChainRelabeledAdvanceGraphIso level remaining first second.vertices second.point second.returned iso.graph iso.fresh iso.root choice,
      selfcore_literal_native_advance_child_transport_fresh level remaining first second.vertices second.point second.returned iso.graph iso.fresh iso.root choice,
      selfcore_literal_native_advance_child_transport_root level remaining first second.vertices second.point second.returned iso.graph iso.fresh iso.root choice,
      selfcore_literal_native_advance_child_transport_mark level remaining first second.vertices second.point second.returned iso.graph iso.fresh iso.root choice,
      selfcore_literal_native_advance_child_transport_ALL_minimum_getters level remaining first second.vertices second.point second.returned iso.graph iso.fresh iso.root choice⟩
  exact advanceCastTransport level remaining old
    (selfcoreNativeChainRelabeledChild remaining first second.vertices second.point second.returned iso.graph iso.fresh)
    second same (labels.forward choice) transport

noncomputable def selfcoreNativeChainWholeTaggedTransport :
    (levels : List SelfcoreLiteralMLevel) →
    (first second : SelfcoreNativeChainState (levels.length+1)) →
    SelfcoreNativeChainStateIso first second →
    (code : SelfcoreLiteralNativeChainCode levels first) →
    (newCode : SelfcoreLiteralNativeChainCode levels second) ×
      SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainProduce levels first code)
        (selfcoreLiteralNativeChainProduce levels second newCode)
  | [],_first,_second,iso,_code => ⟨(),iso⟩
  | level::remaining,first,second,iso,code =>
    let choice := (selfcoreNativeChainIsoChoiceLabels level remaining first second iso).forward code.fst
    let nextIso := selfcoreNativeChainIsoAdvance level remaining first second iso code.fst
    let recursive := selfcoreNativeChainWholeTaggedTransport remaining
      (selfcoreLiteralNativeChainAdvance level remaining first code.fst)
      (selfcoreLiteralNativeChainAdvance level remaining second choice) nextIso code.snd
    ⟨⟨choice,recursive.fst⟩,recursive.snd⟩
termination_by structural levels => levels

section
variable (levels : List SelfcoreLiteralMLevel)
  (first second : SelfcoreNativeChainState (levels.length+1))
  (iso : SelfcoreNativeChainStateIso first second)
  (code : SelfcoreLiteralNativeChainCode levels first)

noncomputable def selfcoreNativeChainWholeTransportedCode : SelfcoreLiteralNativeChainCode levels second :=
  (selfcoreNativeChainWholeTaggedTransport levels first second iso code).fst

noncomputable def selfcoreNativeChainWholeTransportedStateIso :
    SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainProduce levels first code)
      (selfcoreLiteralNativeChainProduce levels second (selfcoreNativeChainWholeTransportedCode levels first second iso code)) :=
  (selfcoreNativeChainWholeTaggedTransport levels first second iso code).snd

theorem selfcore_native_WHOLE_chain_tagged_transport_ALL_edges (a b) :
    (selfcoreLiteralNativeChainProduce levels first code).returned.graph.val a b ↔
      (selfcoreLiteralNativeChainProduce levels second (selfcoreNativeChainWholeTransportedCode levels first second iso code)).returned.graph.val
        ((selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.forward a)
        ((selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.forward b) :=
  (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.edge_iff a b

theorem selfcore_native_WHOLE_chain_tagged_transport_root_mark_fresh :
    (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.forward none=none ∧
    (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.forward
      (some (selfcoreLiteralNativeChainProduce levels first code).point)=
        some (selfcoreLiteralNativeChainProduce levels second (selfcoreNativeChainWholeTransportedCode levels first second iso code)).point ∧
    (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.forward
      (some (selfcoreLiteralNativeChainProduce levels first code).mark)=
        some (selfcoreLiteralNativeChainProduce levels second (selfcoreNativeChainWholeTransportedCode levels first second iso code)).mark :=
  ⟨(selfcoreNativeChainWholeTransportedStateIso levels first second iso code).fresh,
    (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).root,
    (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).mark⟩

theorem selfcore_native_WHOLE_chain_tagged_transport_ALL_minimum_getters
    (source : {a : (selfcoreLiteralNativeChainProduce levels first code).carrier //
      (selfcoreLiteralNativeChainProduce levels first code).returned.graph.val (some a) none}) :
    (selfcoreLiteralNativeChainProduce levels second (selfcoreNativeChainWholeTransportedCode levels first second iso code)).assignment
      ((selfcoreReturnIsoShooterLabels
        (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph
        (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).fresh).forward source)=
      (selfcoreLiteralNativeChainProduce levels first code).assignment source :=
  (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).minimum source

theorem selfcore_native_WHOLE_chain_tagged_transport_BOTH_graph_inverses :
    (∀ a,(selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.backward
      ((selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.forward a)=a) ∧
    (∀ b,(selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.forward
      ((selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.backward b)=b) :=
  ⟨(selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.left_inverse,
    (selfcoreNativeChainWholeTransportedStateIso levels first second iso code).graph.right_inverse⟩

end

end ReducibleFlow.Formal

