module
public import WordHashCommonROMDirectoryReader

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMDirectoryInitialize
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonMetadataMachine (State)
open WordHashCommonROMDirectoryLayout (start)
open WordHashCommonROMDirectoryCells (install plan)
open WordHashCommonROMDirectoryIndex (values)
open WordHashLookupPacket (word)

theorem install_image (dataWidth : Nat) (numbers : List Nat) (memory : WordHashCommonRAM.Memory (layout dataWidth budget))
    (room : start+numbers.length≤budget) (pc : Nat) (ops : List WordHashCommonLoaderPlan.Op)
    (codeRoom : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget memory pc ops) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (install dataWidth memory start numbers) pc ops := by
  induction ops generalizing pc with
  | nil => trivial
  | cons op rest ih =>
    simp only [List.length_cons] at codeRoom
    constructor
    · intro field hf
      have before : 6*pc+field<start := by
        dsimp only [start,WordHashCommonROMFetch.headerOffset]
        omega
      change install dataWidth memory start numbers (WordHashCommonROMLayout.address dataWidth budget (6*pc+field))=_
      rw [WordHashCommonROMDirectoryCells.install_before dataWidth start numbers memory room _ before]
      exact loaded.1 field hf
    · exact ih (pc+1) (by omega) loaded.2

def emit (dataWidth : Nat) (numbers : List Nat) (state : State (layout dataWidth budget)) :=
  WordHashCommonLoaderPlan.execute (plan start numbers) state

theorem emit_count (dataWidth : Nat) (numbers : List Nat) (state : State (layout dataWidth budget)) :
    (emit dataWidth numbers state).2.length=5*numbers.length := by
  rw [emit,WordHashCommonLoaderPlan.execute_length,WordHashCommonROMDirectoryCells.plan_length]

theorem emit_memory (dataWidth : Nat) (numbers : List Nat) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1)) :
    (emit dataWidth numbers state).1.core.memory=install dataWidth state.core.memory start numbers ∧
    (emit dataWidth numbers state).1.base=state.base ∧ (emit dataWidth numbers state).1.mask=state.mask :=
  WordHashCommonROMDirectoryCells.plan_correct dataWidth start numbers state base mask

@[irreducible] def configure (dataWidth : Nat) (numbers : List Nat) (state : State (layout dataWidth budget)) :
    State (layout dataWidth budget) × Nat :=
  let prepared:=WordHashCommonROMInitialize.profile dataWidth state
  let emitted:=emit dataWidth numbers prepared.1
  (emitted.1,prepared.2+emitted.2.length)

theorem configured (dataWidth : Nat) (numbers : List Nat) (state : State (layout dataWidth budget)) :
    (configure dataWidth numbers state).1.core.memory=
      install dataWidth (WordHashCommonROMInitialize.profile dataWidth state).1.core.memory start numbers ∧
    (configure dataWidth numbers state).1.base=word (width (layout dataWidth budget)) (2^dataWidth) ∧
    (configure dataWidth numbers state).1.mask=word (width (layout dataWidth budget)) (2^dataWidth-1) ∧
    (configure dataWidth numbers state).2=(WordHashCommonROMInitialize.profile dataWidth state).2+5*numbers.length := by
  have hm:=WordHashCommonROMCounter.configured_metadata dataWidth budget 0 WordHashCommonROMInstall.nativeCode state
  have he:=emit_memory dataWidth numbers (WordHashCommonROMInitialize.profile dataWidth state).1 hm.1 hm.2
  unfold configure
  exact ⟨he.1,he.2.1.trans hm.1,he.2.2.trans hm.2,by dsimp only;rw [emit_count]⟩

def profile (dataWidth : Nat) (state : State (layout dataWidth budget)) := configure dataWidth values state

theorem initialized_directory (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    WordHashCommonROMDirectoryIndex.Loaded dataWidth (profile dataWidth state).1.core.memory := by
  unfold profile
  rw [(configured dataWidth values state).1]
  exact WordHashCommonROMDirectoryIndex.actual_loaded dataWidth _

theorem initialized_ROM (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (profile dataWidth state).1.core.memory
      0 WordHashCommonROMInstall.nativeCode := by
  unfold profile
  rw [(configured dataWidth values state).1]
  have room : 0+WordHashCommonROMInstall.nativeCode.length≤WordHashCommonPlanCatalogue.capacity := by
    have h:=WordHashCommonROMInstall.nativeCode_length
    omega
  exact install_image dataWidth values _ WordHashCommonROMDirectoryIndex.actual_room 0 _ room
    (WordHashCommonROMInitialize.initialized_loaded dataWidth state)

theorem initialized_metadata (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (profile dataWidth state).1.base=word (width (layout dataWidth budget)) (2^dataWidth) ∧
    (profile dataWidth state).1.mask=word (width (layout dataWidth budget)) (2^dataWidth-1) :=
  ⟨(configured dataWidth values state).2.1,(configured dataWidth values state).2.2.1⟩

theorem initialized_count (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (profile dataWidth state).2=6*dataWidth+8+30*WordHashCommonROMInstall.nativeCode.length+490 := by
  have h:=(configured dataWidth values state).2.2.2
  rw [(WordHashCommonROMInitialize.initialized_image dataWidth state).2,WordHashCommonROMDirectoryIndex.values_length] at h
  exact h

theorem initialized_rep (dataWidth : Nat) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (profile dataWidth state).1.core.memory logical := by
  unfold profile
  rw [(configured dataWidth values state).1]
  exact WordHashCommonROMDirectoryCells.install_rep dataWidth start values _ logical
    (WordHashCommonROMInitialize.initialized_rep dataWidth state logical h) WordHashCommonROMDirectoryIndex.actual_room

end DynamicLexBFS.WordHashCommonROMDirectoryInitialize
