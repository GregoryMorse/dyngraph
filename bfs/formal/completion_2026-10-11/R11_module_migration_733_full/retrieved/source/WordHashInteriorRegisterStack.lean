module
public import WordHashInteriorKernelCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorRegisterStack
open WordHashLookupPacket
open WordHashInteriorUnlinkCost (StackState)
open WordHashCallerIR (Location)

-- Static programs over the finite caller register inventory. Restoring a
-- register pops its actual word from the returned stack into a scratch word,
-- then executes the write. Neither procedure copies or restores a heap.
def saveCode : List Location → List WordHashInteriorUnlinkCost.Instruction
  | [] => []
  | location::rest => saveCode rest++[.push (.register location)]

def restoreCode : List Location → List WordHashInteriorUnlinkCost.Instruction
  | [] => []
  | location::rest => .pop .address::.write location (.saved .address)::restoreCode rest

theorem run_append {width : Nat} (first second : List WordHashInteriorUnlinkCost.Instruction) (state : StackState width) :
    WordHashInteriorUnlinkCost.run (first++second) state=
      WordHashInteriorUnlinkCost.run second (WordHashInteriorUnlinkCost.run first state) := by
  induction first generalizing state with
  | nil => rfl
  | cons head rest ih => simp only [List.cons_append,WordHashInteriorUnlinkCost.run,ih]

theorem save_output {width : Nat} (locations : List Location) (state : StackState width) :
    WordHashInteriorUnlinkCost.run (saveCode locations) state={state with words:=locations.map state.store.registers++state.words} := by
  induction locations with
  | nil => rfl
  | cons location rest ih =>
    rw [saveCode,run_append,ih]
    rfl

theorem restore_output {width : Nat} (locations : List Location) (state : StackState width)
    (original : WordHashCallerLayout.Registers width) (suffix : List (Word width))
    (hs : state.words=locations.map original++suffix) :
    let out:=WordHashInteriorUnlinkCost.run (restoreCode locations) state
    (∀ location,out.store.registers location=if location∈locations then original location else state.store.registers location) ∧
      out.store.heap=state.store.heap ∧ out.words=suffix := by
  induction locations generalizing state with
  | nil =>
    dsimp only [restoreCode,WordHashInteriorUnlinkCost.run]
    refine ⟨?_,rfl,?_⟩
    · intro location;simp
    · simpa only [List.map_nil,List.nil_append] using hs
  | cons location rest ih =>
    let next:=WordHashInteriorUnlinkCost.execute (.write location (.saved .address))
      (WordHashInteriorUnlinkCost.execute (.pop .address) state)
    have hn : next.words=rest.map original++suffix := by
      simp [next,WordHashInteriorUnlinkCost.execute,hs,WordHashInteriorUnlinkCost.read,
        WordHashInteriorUnlinkCost.savedGet,WordHashInteriorUnlinkCost.savedPut]
    have hw : next.store=WordHashFlatCaller.write state.store location (original location) := by
      simp [next,WordHashInteriorUnlinkCost.execute,hs,WordHashInteriorUnlinkCost.read,
        WordHashInteriorUnlinkCost.savedGet,WordHashInteriorUnlinkCost.savedPut]
    have hr:=ih next hn
    change (∀ target,(WordHashInteriorUnlinkCost.run (restoreCode rest) next).store.registers target=
      if target∈location::rest then original target else state.store.registers target) ∧
      (WordHashInteriorUnlinkCost.run (restoreCode rest) next).store.heap=state.store.heap ∧
      (WordHashInteriorUnlinkCost.run (restoreCode rest) next).words=suffix
    refine ⟨?_,?_,hr.2.2⟩
    · intro target
      rw [hr.1,hw]
      simp only [WordHashFlatCaller.write,WordHashCallerLayout.write,List.mem_cons]
      by_cases he : target=location <;> by_cases hm : target∈rest <;> simp_all
    · rw [hr.2.1,hw];rfl

theorem bound_append (first second : List WordHashInteriorUnlinkCost.Instruction) :
    WordHashInteriorUnlinkCost.bound (first++second)+1=WordHashInteriorUnlinkCost.bound first+WordHashInteriorUnlinkCost.bound second := by
  induction first with
  | nil => simp only [List.nil_append,WordHashInteriorUnlinkCost.bound];omega
  | cons head rest ih => simp only [List.cons_append,WordHashInteriorUnlinkCost.bound];omega

theorem save_bound (locations : List Location) : WordHashInteriorUnlinkCost.bound (saveCode locations)=4*locations.length+1 := by
  induction locations with
  | nil => rfl
  | cons head rest ih =>
    have h:=bound_append (saveCode rest) [.push (.register head)]
    simp only [WordHashInteriorUnlinkCost.bound,WordHashInteriorUnlinkCost.instructionBound,ih] at h
    simp only [saveCode,List.length_cons]
    omega

theorem restore_bound (locations : List Location) : WordHashInteriorUnlinkCost.bound (restoreCode locations)=9*locations.length+1 := by
  induction locations with
  | nil => rfl
  | cons head rest ih =>
    simp only [restoreCode,WordHashInteriorUnlinkCost.bound,WordHashInteriorUnlinkCost.instructionBound,ih,List.length_cons]
    omega

theorem restore_complete {width : Nat} (state : StackState width) (original : WordHashCallerLayout.Registers width)
    (suffix : List (Word width)) (hs : state.words=WordHashCallerLayout.locations.map original++suffix) :
    let out:=WordHashInteriorUnlinkCost.run (restoreCode WordHashCallerLayout.locations) state
    out.store.registers=original ∧ out.words=suffix ∧ out.store.heap=state.store.heap := by
  have h:=restore_output WordHashCallerLayout.locations state original suffix hs
  refine ⟨funext (fun location=>?_),h.2.2,h.2.1⟩
  exact (h.1 location).trans (ite_eq_left (WordHashCallerLayout.locations_complete location))

theorem save_work {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.charged (saveCode WordHashCallerLayout.locations) state).2≤317 := by
  have h:=WordHashInteriorUnlinkCost.work_bound (saveCode WordHashCallerLayout.locations) state
  rw [save_bound,WordHashCallerLayout.location_count] at h
  exact h

theorem restore_work {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.charged (restoreCode WordHashCallerLayout.locations) state).2≤712 := by
  have h:=WordHashInteriorUnlinkCost.work_bound (restoreCode WordHashCallerLayout.locations) state
  rw [restore_bound,WordHashCallerLayout.location_count] at h
  exact h

end DynamicLexBFS.WordHashInteriorRegisterStack
