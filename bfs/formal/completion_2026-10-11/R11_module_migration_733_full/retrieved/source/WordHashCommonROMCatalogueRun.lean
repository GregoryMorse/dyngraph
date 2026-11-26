module
public import WordHashCommonROMPlanLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMCatalogueRun
open WordHashCommonFamily (Entry)
open WordHashCommonLoaderPlan (Op)
open WordHashCommonPlanCatalogue (code catalogue)
open WordHashCommonROMInstall (flatten nativeCode ImageLoaded)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonLayout (width)

-- This computes the fixed catalogue offsets. Reading a physical directory
-- and its construction charge remain separate obligations.
def locate (entry : Entry) : List (Entry × List Op) → Nat × List Op
  | [] => (0,[])
  | (key,plan)::rest => if key=entry then (0,plan) else
      let later:=locate entry rest
      (plan.length+later.1,later.2)

@[irreducible] def position (entry : Entry) : Nat := (locate entry catalogue).1

theorem generated_slice (entries : List Entry) (entry : Entry) (member : entry∈entries) :
    ∃ front suffix,
      flatten (entries.map (fun key=>(key,code key)))=front++(code entry++suffix) ∧
      (locate entry (entries.map (fun key=>(key,code key)))).1=front.length := by
  induction entries with
  | nil => cases member
  | cons head rest ih =>
    by_cases same : head=entry
    · subst head
      exact ⟨[],flatten (rest.map (fun key=>(key,code key))),rfl,by simp only [List.map_cons,locate,ite_true,List.length_nil]⟩
    · have later : entry∈rest := by
        rcases List.mem_cons.mp member with eqv|inside
        · exact False.elim (same eqv.symm)
        · exact inside
      obtain ⟨front,suffix,split,offset⟩:=ih later
      refine ⟨code head++front,suffix,?_,?_⟩
      · simp only [List.map_cons,flatten,split,List.append_assoc]
      · simp only [List.map_cons,locate,ite_eq_right same,List.length_append,offset]

theorem actual_slice (entry : Entry) :
    ∃ front suffix,nativeCode=front++(code entry++suffix) ∧ position entry=front.length := by
  obtain ⟨front,suffix,split,offset⟩:=generated_slice WordHashCommonFamily.inventory entry
    (WordHashCommonFamily.inventory_complete entry)
  refine ⟨front,suffix,?_,?_⟩
  · unfold nativeCode
    exact split
  · unfold position
    exact offset

theorem position_room (entry : Entry) : position entry+(code entry).length≤WordHashCommonPlanCatalogue.capacity := by
  obtain ⟨front,suffix,split,offset⟩:=actual_slice entry
  have h:=congrArg (fun xs : List Op=>xs.length) split
  simp only [List.length_append] at h
  have total:=WordHashCommonROMInstall.nativeCode_length
  rw [offset]
  omega

theorem image_suffix (dataWidth reserved pc : Nat) (front suffix : List Op)
    (memory : WordHashCommonRAM.Memory (layout dataWidth reserved))
    (h : ImageLoaded dataWidth reserved memory pc (front++suffix)) :
    ImageLoaded dataWidth reserved memory (pc+front.length) suffix := by
  induction front generalizing pc with
  | nil => simpa only [List.nil_append,List.length_nil,Nat.add_zero] using h
  | cons op rest ih =>
    have sum : pc+(op::rest).length=(pc+1)+rest.length := by simp only [List.length_cons];omega
    rw [sum]
    exact ih (pc+1) h.2

theorem image_prefix (dataWidth reserved pc : Nat) (front suffix : List Op)
    (memory : WordHashCommonRAM.Memory (layout dataWidth reserved))
    (h : ImageLoaded dataWidth reserved memory pc (front++suffix)) :
    ImageLoaded dataWidth reserved memory pc front := by
  induction front generalizing pc with
  | nil => trivial
  | cons op rest ih => exact ⟨h.1,ih (pc+1) h.2⟩

theorem actual_loaded (dataWidth : Nat) (entry : Entry) (memory : WordHashCommonRAM.Memory (layout dataWidth budget))
    (h : ImageLoaded dataWidth budget memory 0 nativeCode) :
    ImageLoaded dataWidth budget memory (position entry) (code entry) := by
  obtain ⟨front,suffix,split,offset⟩:=actual_slice entry
  rw [split] at h
  have later:=image_suffix dataWidth budget 0 front (code entry++suffix) memory h
  have front:=image_prefix dataWidth budget (0+front.length) (code entry) suffix memory later
  rw [offset]
  simpa only [Nat.zero_add] using front

theorem initialized_loaded (dataWidth : Nat) (entry : Entry) (state : State (layout dataWidth budget)) :
    ImageLoaded dataWidth budget (WordHashCommonROMInitialize.profile dataWidth state).1.core.memory
      (position entry) (code entry) :=
  actual_loaded dataWidth entry _ (WordHashCommonROMInitialize.initialized_loaded dataWidth state)

theorem family_correct_cost (dataWidth : Nat) (entry : Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      WordHashLookupPacket.word (width (layout dataWidth budget)) (position entry))
    (fuel : (state.core.registers .fuel).val=(code entry).length)
    (loaded : ImageLoaded dataWidth budget state.core.memory 0 nativeCode) :
    WordHashCommonROMObservation.view (WordHashCommonROMLoop.profile dataWidth budget state).1=
      WordHashCommonROMObservation.view (WordHashCommonROMCounter.written dataWidth budget
        (WordHashCommonLoaderPlan.execute (code entry) state).1
        (WordHashLookupPacket.word (width (layout dataWidth budget)) (position entry+(code entry).length))) ∧
    (WordHashCommonROMLoop.profile dataWidth budget state).2≤46*(code entry).length+2 :=
  WordHashCommonROMPlanLoop.loop_correct_cost dataWidth (position entry) (code entry) state base stored fuel
    (position_room entry) (actual_loaded dataWidth entry state.core.memory loaded)
    (WordHashCommonROMStoreSafety.family_safe dataWidth budget entry state base)

theorem family_ROM_preserved (dataWidth : Nat) (entry : Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      WordHashLookupPacket.word (width (layout dataWidth budget)) (position entry))
    (fuel : (state.core.registers .fuel).val=(code entry).length)
    (loaded : ImageLoaded dataWidth budget state.core.memory 0 nativeCode) :
    ImageLoaded dataWidth budget (WordHashCommonROMLoop.profile dataWidth budget state).1.core.memory 0 nativeCode := by
  have fullRoom : 0+nativeCode.length≤WordHashCommonPlanCatalogue.capacity := by
    have h:=WordHashCommonROMInstall.nativeCode_length
    omega
  exact WordHashCommonROMPlanLoop.loop_image dataWidth (position entry) (code entry) state base stored fuel
    (position_room entry) (actual_loaded dataWidth entry state.core.memory loaded)
    (WordHashCommonROMStoreSafety.family_safe dataWidth budget entry state base) 0 nativeCode fullRoom loaded

end DynamicLexBFS.WordHashCommonROMCatalogueRun
