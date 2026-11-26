module
public import WordHashPhysicalCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalCoreObservation
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashPhysicalStack (State Rep outside)
open WordHashInteriorUnlinkCost (StackState)

theorem execute_agrees {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width→Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (memory : ∀ a,outside base capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base capacity limit frame)
    (space : WordHashPhysicalCore.Budget capacity stack.words frame) :
    let actual:=WordHashPhysicalCore.execute base limit frame scratch edit physical
    let expected:=WordHashInteriorCore.execute limit frame heap scratch edit
    actual.frame=expected.frame ∧ actual.accepted=expected.accepted ∧
      ∀ a,outside base capacity a→actual.core.store.heap a=expected.heap a := by
  have result:=WordHashPhysicalCore.execute_refines base capacity limit frame heap scratch edit stack physical h memory geometry space
  have banks : 1+7*limit.val<2^width := by
    have past:=geometry.pastBanks;have fits:=geometry.fits;omega
  have semantic:=WordHashInteriorCoreCost.execute_result limit frame heap scratch edit stack geometry.literals banks
  exact ⟨result.frame.trans (congrArg WordHashErasedResidentCore.Outcome.frame semantic),
    result.accepted.trans (congrArg WordHashErasedResidentCore.Outcome.accepted semantic),
    fun a ha=>(result.heap a ha).trans (congrArg (fun out=>out.heap a) semantic)⟩

theorem execute_congr {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width→Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width)
    (leftStack rightStack : StackState width) (left right : State width)
    (hl : Rep base capacity leftStack left) (hr : Rep base capacity rightStack right)
    (ml : ∀ a,outside base capacity a→leftStack.store.heap a=heap a)
    (mr : ∀ a,outside base capacity a→rightStack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base capacity limit frame)
    (sl : WordHashPhysicalCore.Budget capacity leftStack.words frame)
    (sr : WordHashPhysicalCore.Budget capacity rightStack.words frame) :
    let a:=WordHashPhysicalCore.execute base limit frame scratch edit left
    let b:=WordHashPhysicalCore.execute base limit frame scratch edit right
    a.frame=b.frame ∧ a.accepted=b.accepted ∧ ∀ address,outside base capacity address→
      a.core.store.heap address=b.core.store.heap address := by
  have a:=execute_agrees base capacity limit frame heap scratch edit leftStack left hl ml geometry sl
  have b:=execute_agrees base capacity limit frame heap scratch edit rightStack right hr mr geometry sr
  exact ⟨a.1.trans b.1.symm,a.2.1.trans b.2.1.symm,fun address ha=>(a.2.2 address ha).trans (b.2.2 address ha).symm⟩

end DynamicLexBFS.WordHashPhysicalCoreObservation
