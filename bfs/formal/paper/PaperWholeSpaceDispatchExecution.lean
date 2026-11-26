module
public import PaperWholeSpaceDispatch
public import PaperRawEntryFacts

@[expose] public section

/-! LEX:thm:correct. Isolate the active guard/cut execution equation from
the invariant and expected-cost proof. Keep nested priced programs opaque
while substituting the returned pivot and native metadata. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open PaperVerifierMeter

attribute [local irreducible] PaperWholeSpaceActivePublish.execute PaperRawEntryProgram.probe cut

theorem active_execution {width : Nat} (bits : Nat) (ins : Bool) (r x y T : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperRawEntryProgram.State) (source : PaperStoredRegistration.State Nat)
    (reply : (PaperRawEntryProgram.probe bits ins x y seed old.core.fields).value.1=false)
    (index : let guard := PaperRawEntryProgram.probe bits ins x y seed old.core.fields
      let ready := {old with core := {old.core with fields := guard.value.2}}
      (cut bits x seed ready).value.1=T)
    (native : let guard := PaperRawEntryProgram.probe bits ins x y seed old.core.fields
      let ready := {old with core := {old.core with fields := guard.value.2}}
      PaperRawEntryModel.Native (cut bits x seed ready).value.2 source) :
    let guard := PaperRawEntryProgram.probe bits ins x y seed old.core.fields
    let ready := {old with core := {old.core with fields := guard.value.2}}
    let queried := cut bits x seed ready
    let base := source.base.base.base.core
    let changed := PaperWholeSpaceActivePublish.execute bits ins r x y T base.globalOrder.count base.registered
      base.machine.base.certificate.next base.machine.base.nextSlot source.tip base.globalOrder.links
      source.base.base.base.rank source.base.bounds seed queried.value.2.core.fields
    execute bits ins r x y seed old = ⟨PaperWholeSpaceActivePublish.toEntry base.registered changed.value,
      units guard+units queried+units changed+256,0⟩ := by
  let guard := PaperRawEntryProgram.probe bits ins x y seed old.core.fields
  let ready := {old with core := {old.core with fields := guard.value.2}}
  let queried := cut bits x seed ready
  have idx : queried.value.1=T := index
  have fields := PaperRawEntryFacts.native_eta queried.value.2 source native
  have notIdle : guard.value.1=false := reply
  have unfolded : execute bits ins r x y seed old =
      (let state := queried.value.2
       let changed := PaperWholeSpaceActivePublish.execute bits ins r x y queried.value.1 state.core.count state.registered
         state.core.nextNode state.core.nextSlot state.tip state.core.links state.core.rank state.boundaries seed state.core.fields
       (⟨PaperWholeSpaceActivePublish.toEntry state.registered changed.value,units guard+units queried+units changed+256,0⟩ :
         Result PaperRawEntryProgram.State)) := by
    unfold execute
    change (if guard.value.1 then _ else _) = _
    rw [notIdle]
    rfl
  rw [unfolded]
  dsimp only
  rw [idx,fields] <;> rfl

end DynamicLexBFS.PaperWholeSpaceDispatch
