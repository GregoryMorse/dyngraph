module
public import WordHashCommonBackendCPUUnwind

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlink
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  (WordHashCommonBackendCPUUnwind.run dataWidth base (WordHashCommonBackendCPUUnwindDomain.initialized dataWidth base state)).val

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  let descended:=WordHashCommonBackendCPUUnwindDomain.initialized dataWidth base state
  let returned:=WordHashCommonBackendCPUUnwind.profile dataWidth base descended
  (run dataWidth base state,
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUDepthInitialize.code dataWidth))) state.val).2+
    (WordHashCommonBackendCPUUnlinkDescent.profile dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)).2+returned.2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnwind.run
  WordHashCommonBackendCPUUnwind.profile WordHashCommonBackendCPUUnlinkDescent.profile

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state).1=run dataWidth base state := rfl

attribute [local irreducible] profile run

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalLoops.unlink base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Typed dataWidth (run dataWidth base state).val (word dataWidth 0) ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (profile dataWidth base state).2≤(3*WordHashCommonROMNativeCall.allowance+9682)*WordHashUnlinkMachine.visits base.val reference+7 := by
  have joined {S P R D : Type} (start : S → P) (finish : P → P) (output : P → S)
      (input : S → R → Prop) (relation : S → R × D → Prop)
      (descend : R → R × D) (unwind : R × D → R × D)
      (work : S → Nat) (tail : P → Nat) (visits : R → Nat) (depth : D → Nat) (allowance : Nat)
      (initial : ∀ current target,input current target →
        relation (output (start current)) (descend target) ∧ work current≤(2*allowance+2748)*visits target+7)
      (returned : ∀ current target,relation (output current) target →
        relation (output (finish current)) (unwind target) ∧ tail current≤(allowance+6934)*(depth target.2+1))
      (counted : ∀ target,depth (descend target).2+1=visits target)
      (current : S) (target : R) (ready : input current target) :
      relation (output (finish (start current))) (unwind (descend target)) ∧
        work current+tail (start current)≤(3*allowance+9682)*visits target+7 := by
    as_aux_lemma =>
      have first:=initial current target ready
      have second:=returned (start current) (descend target) first.1
      rw [counted] at second
      refine ⟨second.1,?_⟩
      have coefficient : 3*allowance+9682=(2*allowance+2748)+(allowance+6934) := by omega
      rw [coefficient,Nat.add_mul]
      omega
  let input := fun (current : Live dataWidth) (target : WordHashPhysicalStack.State dataWidth)=>
    Rep dataWidth current.val.core.memory logical ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) target ∧ Cache dataWidth (backend dataWidth logical)
  let relation := fun (current : Live dataWidth) (target : WordHashPhysicalStack.State dataWidth × Word dataWidth)=>
    ∃ view,Rep dataWidth current.val.core.memory view ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target.1 ∧ Cache dataWidth (backend dataWidth view) ∧
      Typed dataWidth current.val target.2 ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth view=WordHashCommonBackendCPUDepthFields.frame dataWidth logical
  let descend := fun target : WordHashPhysicalStack.State dataWidth=>WordHashUnlinkMachine.descend base.val (word dataWidth 0) target
  let unwind := fun target : WordHashPhysicalStack.State dataWidth × Word dataWidth=>
    (WordHashUnlinkMachine.unwind base.val target.2 target.1,word dataWidth 0)
  let work := fun current : Live dataWidth=>
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUDepthInitialize.code dataWidth))) current.val).2+
      (WordHashCommonBackendCPUUnlinkDescent.profile dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth current)).2
  have initial (current : Live dataWidth) (target : WordHashPhysicalStack.State dataWidth) (ready : input current target) :
      relation (WordHashCommonBackendCPUUnwindDomain.initialized dataWidth base current).val (descend target) ∧
        work current≤(2*WordHashCommonROMNativeCall.allowance+2748)*WordHashUnlinkMachine.visits base.val target+7 := by
    obtain ⟨view,b,c,k,t,f,bounded⟩:=WordHashCommonBackendCPUUnlinkDescent.initialized_correct_cost dataWidth base current logical target ready.1 ready.2.1 ready.2.2
    have same : WordHashCommonBackendCPUUnwindDomain.initialized dataWidth base current=
        ⟨WordHashCommonBackendCPUUnlinkDescent.run dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth current),
          WordHashCommonBackendCPUUnwindDomain.initialized_ready dataWidth base current⟩ := rfl
    have transported:=congrArg (fun next : Live dataWidth=>relation next (descend target)) (congrArg Subtype.val same)
    exact ⟨Eq.mpr transported ⟨view,b,c,k,t,f⟩,bounded⟩
  have returned (current : WordHashCommonBackendCPUUnwindDomain.Live dataWidth)
      (target : WordHashPhysicalStack.State dataWidth × Word dataWidth) (ready : relation current.val target) :
      relation (WordHashCommonBackendCPUUnwind.run dataWidth base current).val (unwind target) ∧
        (WordHashCommonBackendCPUUnwind.profile dataWidth base current).2≤(WordHashCommonROMNativeCall.allowance+6934)*(target.2.val+1) := by
    as_aux_lemma =>
      obtain ⟨view,b,c,k,t,f⟩:=ready
      obtain ⟨following,fb,fc,fk,ft,ff,bounded⟩:=WordHashCommonBackendCPUUnwind.correct_cost dataWidth base current view target.1 target.2 b c k t
      exact ⟨⟨following,fb,fc,fk,ft,ff.trans f⟩,bounded⟩
  have counted (target : WordHashPhysicalStack.State dataWidth) :
      (descend target).2.val+1=WordHashUnlinkMachine.visits base.val target := by
    have zero : (word dataWidth 0).val=0 := WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _)
    have actual:=WordHashUnlinkMachine.depth_visits base.val (word dataWidth 0) target
      (by rw [zero,Nat.zero_add];exact (WordHashInteriorLookup.fuel target.store).isLt)
    simpa only [zero,Nat.zero_add] using actual
  have actual:=joined (WordHashCommonBackendCPUUnwindDomain.initialized dataWidth base)
    (WordHashCommonBackendCPUUnwind.run dataWidth base) Subtype.val input relation descend unwind work
    (fun current=>(WordHashCommonBackendCPUUnwind.profile dataWidth base current).2)
    (WordHashUnlinkMachine.visits base.val) (fun value : Word dataWidth=>value.val) WordHashCommonROMNativeCall.allowance
    initial returned counted state reference ⟨bank,core,cache⟩
  obtain ⟨following,b,c,k,t,f⟩:=actual.1
  have same_reference (target : WordHashPhysicalStack.State dataWidth) :
      (unwind (descend target)).1=WordHashPhysicalLoops.unlink base.val target := by
    as_aux_lemma =>
      unfold WordHashPhysicalLoops.unlink WordHashUnlinkMachine.run
      rfl
  rw [same_reference] at c
  have same_runtime : (fun current : Live dataWidth=>
      (WordHashCommonBackendCPUUnwind.run dataWidth base (WordHashCommonBackendCPUUnwindDomain.initialized dataWidth base current)).val)=
        run dataWidth base := by
    as_aux_lemma =>
      unfold run
      rfl
  rw [congrFun same_runtime state] at b t
  refine ⟨following,b,c,k,t,f,?_⟩
  have same_cost : (profile dataWidth base state).2=work state+
      (WordHashCommonBackendCPUUnwind.profile dataWidth base (WordHashCommonBackendCPUUnwindDomain.initialized dataWidth base state)).2 := by
    unfold profile
    rfl
  rw [same_cost]
  exact actual.2

theorem depth_zero (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendCPUUnwindDomain.depthValue dataWidth (run dataWidth base state)=0 := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  obtain ⟨following,_,_,_,typed,_,_⟩:=correct_cost dataWidth base state logical reference bank core cache
  exact (WordHashCommonBackendCPUUnwindDomain.value dataWidth _ (word dataWidth 0) typed).trans
    (WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _))

end DynamicLexBFS.WordHashCommonBackendCPUUnlink
