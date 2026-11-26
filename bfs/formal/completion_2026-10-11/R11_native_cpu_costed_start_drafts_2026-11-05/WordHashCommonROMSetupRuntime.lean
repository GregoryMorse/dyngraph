module
public import WordHashCommonColdRuntime
public import WordHashCommonLoaderRuntime
public import WordHashCommonROMDirectoryInitialize

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMSetupRuntime
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity

def seeded (dataWidth : Nat) (state : State (layout dataWidth budget)) := WordHashCommonColdRuntime.run (layout dataWidth budget) state

def loaded (dataWidth : Nat) (state : State (layout dataWidth budget)) :=
  WordHashCommonLoaderRuntime.run (layout dataWidth budget) WordHashCommonROMInitialize.initializer (seeded dataWidth state)

def run (dataWidth : Nat) (state : State (layout dataWidth budget)) :=
  WordHashCommonLoaderRuntime.run (layout dataWidth budget)
    (WordHashCommonROMDirectoryCells.plan WordHashCommonROMDirectoryLayout.start WordHashCommonROMDirectoryIndex.values) (loaded dataWidth state)

def charge (dataWidth : Nat) (state : State (layout dataWidth budget)) :=
  WordHashCommonColdRuntime.charge (layout dataWidth budget) state+
    WordHashCommonLoaderRuntime.charge (layout dataWidth budget) WordHashCommonROMInitialize.initializer (seeded dataWidth state)+
    WordHashCommonLoaderRuntime.charge (layout dataWidth budget)
      (WordHashCommonROMDirectoryCells.plan WordHashCommonROMDirectoryLayout.start WordHashCommonROMDirectoryIndex.values) (loaded dataWidth state)

theorem erasure (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (WordHashCommonROMDirectoryInitialize.profile dataWidth state).1=run dataWidth state := by
  have imageState (pc : Nat) (ops : List WordHashCommonLoaderPlan.Op) (before : State (layout dataWidth budget)) :
      (WordHashCommonROMInitialize.configure dataWidth budget pc ops before).1=
        WordHashCommonLoaderRuntime.run (layout dataWidth budget) (WordHashCommonROMInitialize.image pc ops)
          (WordHashCommonColdRuntime.run (layout dataWidth budget) before) := by
    as_aux_lemma =>
      unfold WordHashCommonROMInitialize.configure
      simp only [WordHashCommonColdRuntime.erasure,WordHashCommonLoaderRuntime.erasure]
  have plan : WordHashCommonROMInitialize.image 0 WordHashCommonROMInstall.nativeCode=WordHashCommonROMInitialize.initializer := by
    unfold WordHashCommonROMInitialize.initializer
    rfl
  have image : (WordHashCommonROMInitialize.profile dataWidth state).1=loaded dataWidth state :=
    (imageState 0 WordHashCommonROMInstall.nativeCode state).trans
      (congrArg (fun code=>WordHashCommonLoaderRuntime.run (layout dataWidth budget) code (WordHashCommonColdRuntime.run (layout dataWidth budget) state)) plan)
  have generic {S E : Type} (before : S×Nat) (emit : S→S×List E) (next : S) (same : before.1=next) :
      (let prepared:=before
       let emitted:=emit prepared.1
       (emitted.1,prepared.2+emitted.2.length)).1=(emit next).1 := by
    as_aux_lemma => exact congrArg (fun value=>(emit value).1) same
  have combined : (WordHashCommonROMDirectoryInitialize.profile dataWidth state).1=
      (WordHashCommonROMDirectoryInitialize.emit dataWidth WordHashCommonROMDirectoryIndex.values (loaded dataWidth state)).1 := by
    unfold WordHashCommonROMDirectoryInitialize.profile WordHashCommonROMDirectoryInitialize.configure
    exact generic (WordHashCommonROMInitialize.profile dataWidth state)
      (WordHashCommonROMDirectoryInitialize.emit dataWidth WordHashCommonROMDirectoryIndex.values) (loaded dataWidth state) image
  exact combined.trans (WordHashCommonLoaderRuntime.erasure (layout dataWidth budget)
    (WordHashCommonROMDirectoryCells.plan WordHashCommonROMDirectoryLayout.start WordHashCommonROMDirectoryIndex.values) (loaded dataWidth state))

theorem memory (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (run dataWidth state).core.memory=WordHashCommonROMDirectoryCells.install dataWidth
      (WordHashCommonROMInstall.install dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode)
      WordHashCommonROMDirectoryLayout.start WordHashCommonROMDirectoryIndex.values := by
  have result:=(WordHashCommonROMDirectoryInitialize.configured dataWidth WordHashCommonROMDirectoryIndex.values state).1
  change (WordHashCommonROMDirectoryInitialize.profile dataWidth state).1.core.memory=_ at result
  rw [erasure,(WordHashCommonROMInitialize.initialized_image dataWidth state).1] at result
  exact result

theorem cache_fields (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (run dataWidth state).base=WordHashLookupPacket.word (WordHashCommonLayout.width (layout dataWidth budget)) (2^dataWidth) ∧
      (run dataWidth state).mask=WordHashLookupPacket.word (WordHashCommonLayout.width (layout dataWidth budget)) (2^dataWidth-1) ∧
      WordHashCommonROMDirectoryIndex.Loaded dataWidth (run dataWidth state).core.memory ∧
      WordHashCommonROMInstall.ImageLoaded dataWidth budget (run dataWidth state).core.memory 0 WordHashCommonROMInstall.nativeCode := by
  have metadata:=WordHashCommonROMDirectoryInitialize.initialized_metadata dataWidth state
  have directory:=WordHashCommonROMDirectoryInitialize.initialized_directory dataWidth state
  have rom:=WordHashCommonROMDirectoryInitialize.initialized_ROM dataWidth state
  rw [erasure] at metadata directory rom
  exact ⟨metadata.1,metadata.2,directory,rom⟩

theorem typed (dataWidth : Nat) (state : State (layout dataWidth budget)) (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (before : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (run dataWidth state).core.memory logical := by
  have result:=WordHashCommonROMDirectoryInitialize.initialized_rep dataWidth state logical before
  rw [erasure] at result
  exact result

theorem charge_exact (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    charge dataWidth state=5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+497 := by
  have cold:=(WordHashCommonColdRuntime.correct_cost (layout dataWidth budget) state).2.2.2
  simp only [charge,WordHashCommonLoaderRuntime.charge_exact,WordHashCommonROMInitialize.initializer,
    WordHashCommonROMInitialize.image_length,WordHashCommonROMDirectoryCells.plan_length,
    WordHashCommonROMDirectoryIndex.values_length,cold]
  change 5*dataWidth+7+30*WordHashCommonROMInstall.nativeCode.length+5*98=5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+497
  omega

end DynamicLexBFS.WordHashCommonROMSetupRuntime
