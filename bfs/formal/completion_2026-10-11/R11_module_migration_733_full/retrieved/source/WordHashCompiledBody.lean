module
public import WordHashExpressionRegisters

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCompiledBody
open WordHashLookupPacket
open WordHashFlatCaller (Store)
open WordHashExpressionRegisters (Registers Instruction read)
open WordHashMachineABI (Expr Test Code)

structure State (width slots : Nat) where
  store : Store width
  scratch : Registers width slots

inductive Comparison where
  | equal | less

def compare {width : Nat} : Comparison → Word width → Word width → Bool
  | .equal,left,right => decide (left.val=right.val)
  | .less,left,right => decide (left.val<right.val)

inductive Program (width : Nat) where
  | skip
  | assign (location : WordHashCallerIR.Location) (code : List (Instruction width))
  | store (code : List (Instruction width))
  | sequence (first second : Program width)
  | branch (comparison : Comparison) (code : List (Instruction width)) (yes no : Program width)

def prepare {width slots : Nat} (code : List (Instruction width)) (state : State width slots) : State width slots :=
  {state with scratch:=WordHashExpressionRegisters.run state.store code state.scratch}

def assigned {width slots : Nat} (location : WordHashCallerIR.Location) (state : State width slots) : State width slots :=
  {state with store:=WordHashFlatCaller.write state.store location (read state.scratch 0)}

def stored {width slots : Nat} (state : State width slots) : State width slots :=
  {state with store:={state.store with heap:=WordHashHeapSlices.write state.store.heap (read state.scratch 0) (read state.scratch 1)}}

def checked {width slots : Nat} (comparison : Comparison) (state : State width slots) : Bool :=
  compare comparison (read state.scratch 0) (read state.scratch 1)

-- One finite scratch bank is threaded through both sequential bodies and the
-- selected branch. Input RAM and result RAM are the same store.
def run {width slots : Nat} : Program width → State width slots → State width slots
  | .skip,state => state
  | .assign location code,state => assigned location (prepare code state)
  | .store code,state => stored (prepare code state)
  | .sequence first second,state => run second (run first state)
  | .branch comparison code yes no,state =>
    let ready:=prepare code state
    if checked comparison ready then run yes ready else run no ready

def selected {width slots : Nat} : Program width → State width slots → State width slots × Nat
  | .skip,state => (state,1)
  | .assign location code,state => (assigned location (prepare code state),WordHashExpressionRegisters.work code+1)
  | .store code,state => (stored (prepare code state),WordHashExpressionRegisters.work code+1)
  | .sequence first second,state =>
    let before:=selected first state
    let after:=selected second before.1
    (after.1,before.2+after.2+1)
  | .branch comparison code yes no,state =>
    let ready:=prepare code state
    let next:=if checked comparison ready then selected yes ready else selected no ready
    (next.1,WordHashExpressionRegisters.work code+next.2+2)

theorem selected_erasure {width slots : Nat} (code : Program width) (state : State width slots) :
    (selected code state).1=run code state := by
  induction code generalizing state with
  | skip | assign | store => rfl
  | sequence first second ihf ihs => simp only [selected,run,ihs,ihf]
  | branch comparison code yes no ihy ihn => simp only [selected,run];split <;> simp only [ihy,ihn]

-- Counts expand expression instructions and include fixed outer leaf/branch
-- actions. Concrete code, PC and outer continuation placement remain open.
def profile {width slots : Nat} : Program width → State width slots → State width slots × Nat
  | .skip,state => (state,4)
  | .assign location code,state => (assigned location (prepare code state),(WordHashExpressionRegisters.trace code).length+8)
  | .store code,state => (stored (prepare code state),(WordHashExpressionRegisters.trace code).length+12)
  | .sequence first second,state =>
    let before:=profile first state
    let after:=profile second before.1
    (after.1,before.2+after.2+4)
  | .branch comparison code yes no,state =>
    let ready:=prepare code state
    let next:=if checked comparison ready then profile yes ready else profile no ready
    (next.1,(WordHashExpressionRegisters.trace code).length+next.2+12)

theorem profile_erasure {width slots : Nat} (code : Program width) (state : State width slots) :
    (profile code state).1=run code state := by
  induction code generalizing state with
  | skip | assign | store => rfl
  | sequence first second ihf ihs => simp only [profile,run,ihs,ihf]
  | branch comparison code yes no ihy ihn => simp only [profile,run];split <;> simp only [ihy,ihn]

theorem profile_bound {width slots : Nat} (code : Program width) (state : State width slots) :
    (profile code state).2≤16*(selected code state).2 := by
  induction code generalizing state with
  | skip => change 4≤16*1;omega
  | assign location code | store code =>
    have h:=WordHashExpressionRegisters.trace_bound code
    simp only [profile,selected];omega
  | sequence first second ihf ihs =>
    have hf:=ihf state
    have hs:=ihs (profile first state).1
    rw [profile_erasure,←selected_erasure] at hs
    simp only [profile,selected]
    simp only [profile_erasure,←selected_erasure]
    omega
  | branch comparison code yes no ihy ihn =>
    have hc:=WordHashExpressionRegisters.trace_bound code
    have hy:=ihy (prepare code state)
    have hn:=ihn (prepare code state)
    simp only [profile,selected];split <;> omega

def pair (width : Nat) (left right : Expr) : List (Instruction width) :=
  WordHashExpressionRegisters.compile width 0 left++WordHashExpressionRegisters.compile width 1 right

def pairNeed (left right : Expr) : Nat :=
  max (WordHashExpressionRegisters.depth left) (1+WordHashExpressionRegisters.depth right)

theorem pair_correct {width slots : Nat} (left right : Expr) (state : State width slots)
    (hs : pairNeed left right≤slots+1) :
    read (prepare (pair width left right) state).scratch 0=WordHashFlatABI.evaluate state.store left ∧
      read (prepare (pair width left right) state).scratch 1=WordHashFlatABI.evaluate state.store right := by
  have hl:=WordHashExpressionRegisters.compile_correct state.store 0 left state.scratch (by unfold pairNeed at hs;omega)
  have hr:=WordHashExpressionRegisters.compile_correct state.store 1 right
    (WordHashExpressionRegisters.run state.store (WordHashExpressionRegisters.compile width 0 left) state.scratch)
    (by unfold pairNeed at hs;omega)
  have hk:=hr.2 0 (by omega)
  simp only [prepare,pair,WordHashExpressionRegisters.run_append]
  exact ⟨hk.trans hl.1,hr.1⟩

theorem pair_work (width : Nat) (left right : Expr) :
    WordHashExpressionRegisters.work (pair width left right)=
      WordHashMachineABI.expressionWork left+WordHashMachineABI.expressionWork right := by
  simp only [pair,WordHashExpressionRegisters.work_append,WordHashExpressionRegisters.compile_work]

def testLeft : Test → Expr
  | .equal left _ | .less left _ => left
def testRight : Test → Expr
  | .equal _ right | .less _ right => right
def testComparison : Test → Comparison
  | .equal _ _ => .equal
  | .less _ _ => .less
def testCode (width : Nat) (test : Test) := pair width (testLeft test) (testRight test)
def testNeed (test : Test) := pairNeed (testLeft test) (testRight test)

theorem test_correct {width slots : Nat} (test : Test) (state : State width slots) (hs : testNeed test≤slots+1) :
    checked (testComparison test) (prepare (testCode width test) state)=WordHashFlatABI.test state.store test := by
  have hp:=pair_correct (testLeft test) (testRight test) state hs
  cases test <;> simp only [testCode,testLeft,testRight,checked,testComparison,compare,WordHashFlatABI.test] at hp ⊢ <;>
    rw [hp.1,hp.2]

theorem test_work (width : Nat) (test : Test) :
    WordHashExpressionRegisters.work (testCode width test)+1=WordHashMachineABI.testWork test := by
  cases test <;> simp only [testCode,testLeft,testRight,pair_work,WordHashMachineABI.testWork]

def need : Code → Nat
  | .skip => 0
  | .assign _ expr | .setContext _ expr | .setParameter _ expr | .setFrame _ expr => WordHashExpressionRegisters.depth expr
  | .store address value => pairNeed address value
  | .sequence first second => max (need first) (need second)
  | .branch test yes no => max (testNeed test) (max (need yes) (need no))

def compile (width : Nat) : Code → Program width
  | .skip => .skip
  | .assign field expr => .assign (.packet false field) (WordHashExpressionRegisters.compile width 0 expr)
  | .setContext field expr => .assign (.context field) (WordHashExpressionRegisters.compile width 0 expr)
  | .setParameter field expr => .assign (.parameter field) (WordHashExpressionRegisters.compile width 0 expr)
  | .setFrame field expr => .assign (.frame .current field) (WordHashExpressionRegisters.compile width 0 expr)
  | .store address value => .store (pair width address value)
  | .sequence first second => .sequence (compile width first) (compile width second)
  | .branch test yes no => .branch (testComparison test) (testCode width test) (compile width yes) (compile width no)

theorem compile_correct {width slots : Nat} (code : Code) (state : State width slots) (hs : need code≤slots+1) :
    (run (compile width code) state).store=WordHashFlatABI.run code state.store := by
  induction code generalizing state with
  | skip => rfl
  | assign field expr | setContext field expr | setParameter field expr | setFrame field expr =>
    have he:=(WordHashExpressionRegisters.compile_correct state.store 0 expr state.scratch (by change WordHashExpressionRegisters.depth expr≤slots+1 at hs;omega)).1
    simp only [compile,run,assigned,prepare,WordHashFlatABI.run,he]
  | store address value =>
    have hp:=pair_correct address value state hs
    simp only [compile,run,stored,WordHashFlatABI.run]
    rw [hp.1,hp.2]
    rfl
  | sequence first second ihf ihs =>
    have hf:=ihf state (by unfold need at hs;omega)
    have ht:=ihs (run (compile width first) state) (by unfold need at hs;omega)
    simp only [compile,run,WordHashFlatABI.run,ht,hf]
  | branch test yes no ihy ihn =>
    have hc:=test_correct test state (by unfold need at hs;omega)
    have hy:=ihy (prepare (testCode width test) state) (by unfold need at hs;omega)
    have hn:=ihn (prepare (testCode width test) state) (by unfold need at hs;omega)
    simp only [compile,run,WordHashFlatABI.run,hc]
    split <;> first | exact hy | exact hn

theorem compile_selected {width slots : Nat} (code : Code) (state : State width slots) (hs : need code≤slots+1) :
    (selected (compile width code) state).2=(WordHashFlatABI.charged code state.store).2 := by
  induction code generalizing state with
  | skip => rfl
  | assign field expr | setContext field expr | setParameter field expr | setFrame field expr =>
    simp only [compile,selected,WordHashExpressionRegisters.compile_work,WordHashFlatABI.charged]
  | store address value => simp only [compile,selected,pair_work,WordHashFlatABI.charged]
  | sequence first second ihf ihs =>
    have hf:=ihf state (by unfold need at hs;omega)
    have ht:=ihs (selected (compile width first) state).1 (by unfold need at hs;omega)
    have he:=compile_correct first state (by unfold need at hs;omega)
    rw [←selected_erasure,WordHashFlatABI.run_erasure] at he
    simp only [compile,selected,WordHashFlatABI.charged,hf]
    rw [ht,he]
  | branch test yes no ihy ihn =>
    have hc:=test_correct test state (by unfold need at hs;omega)
    have hy:=ihy (prepare (testCode width test) state) (by unfold need at hs;omega)
    have hn:=ihn (prepare (testCode width test) state) (by unfold need at hs;omega)
    have hw:=test_work width test
    simp only [compile,selected,WordHashFlatABI.charged,hc]
    split
    · rw [hy]
      change WordHashExpressionRegisters.work (testCode width test)+(WordHashFlatABI.charged yes state.store).2+2=_
      omega
    · rw [hn]
      change WordHashExpressionRegisters.work (testCode width test)+(WordHashFlatABI.charged no state.store).2+2=_
      omega

theorem compile_cost {width slots : Nat} (code : Code) (state : State width slots) (hs : need code≤slots+1) :
    (profile (compile width code) state).2≤16*(WordHashFlatABI.charged code state.store).2 := by
  rw [←compile_selected code state hs]
  exact profile_bound _ _

def Admitted {width : Nat} (capacity : Nat) : Program width → Prop
  | .skip => True
  | .assign _ code | .store code => ∀ instruction,instruction∈code → WordHashExpressionRegisters.Fits capacity instruction
  | .sequence first second => Admitted capacity first ∧ Admitted capacity second
  | .branch _ code yes no => (∀ instruction,instruction∈code → WordHashExpressionRegisters.Fits capacity instruction) ∧
      Admitted capacity yes ∧ Admitted capacity no

theorem pair_fits (width capacity : Nat) (left right : Expr) (hs : pairNeed left right≤capacity) :
    ∀ instruction,instruction∈pair width left right → WordHashExpressionRegisters.Fits capacity instruction := by
  intro instruction hi
  rcases List.mem_append.mp hi with hl|hr
  · exact WordHashExpressionRegisters.compile_fits width 0 capacity left (by unfold pairNeed at hs;omega) instruction hl
  · exact WordHashExpressionRegisters.compile_fits width 1 capacity right (by unfold pairNeed at hs;omega) instruction hr

theorem compile_admitted (width capacity : Nat) (code : Code) (hs : need code≤capacity) :
    Admitted capacity (compile width code) := by
  induction code with
  | skip => trivial
  | assign field expr | setContext field expr | setParameter field expr | setFrame field expr =>
    exact WordHashExpressionRegisters.compile_fits width 0 capacity expr (by change WordHashExpressionRegisters.depth expr≤capacity at hs;omega)
  | store address value => exact pair_fits width capacity address value hs
  | sequence first second ihf ihs => exact ⟨ihf (by unfold need at hs;omega),ihs (by unfold need at hs;omega)⟩
  | branch test yes no ihy ihn =>
    exact ⟨pair_fits width capacity _ _ (by unfold need testNeed at hs;omega),
      ihy (by unfold need at hs;omega),ihn (by unfold need at hs;omega)⟩

theorem need_bound (code : Code) : need code≤WordHashMachineABI.bound code := by
  induction code with
  | skip => change 0≤1;omega
  | assign field expr | setContext field expr | setParameter field expr | setFrame field expr =>
    have h:=WordHashExpressionRegisters.depth_le_work expr
    simp only [need,WordHashMachineABI.bound];omega
  | store address value =>
    have ha:=WordHashExpressionRegisters.depth_le_work address
    have hv:=WordHashExpressionRegisters.depth_le_work value
    simp only [need,pairNeed,WordHashMachineABI.bound];omega
  | sequence first second ihf ihs => simp only [need,WordHashMachineABI.bound];omega
  | branch test yes no ihy ihn =>
    have ht : testNeed test≤WordHashMachineABI.testWork test := by
      cases test with
      | equal left right | less left right =>
        have hl:=WordHashExpressionRegisters.depth_le_work left
        have hr:=WordHashExpressionRegisters.depth_le_work right
        simp only [testNeed,testLeft,testRight,pairNeed,WordHashMachineABI.testWork];omega
    simp only [need,WordHashMachineABI.bound];omega

theorem word_correct_cost {width slots : Nat} (code : WordHashWordProgram.Code) (state : State width slots)
    (hs : need (WordHashInteriorLanguage.program code)≤slots+1) :
    (profile (compile width (WordHashInteriorLanguage.program code)) state).1.store=WordHashInteriorStore.run code state.store ∧
      (profile (compile width (WordHashInteriorLanguage.program code)) state).2≤16*(WordHashInteriorStore.charged code state.store).2 := by
  exact ⟨(congrArg State.store (profile_erasure _ _)).trans (compile_correct _ _ hs),compile_cost _ _ hs⟩

end DynamicLexBFS.WordHashCompiledBody
