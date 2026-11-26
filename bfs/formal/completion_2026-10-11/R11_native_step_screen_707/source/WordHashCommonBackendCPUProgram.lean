import WordHashCommonBackendCPUInstructions
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUProgram
open WordHashLookupPacket (Word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (CPURegister State)
open WordHashCommonBackendCPULenses (get)
open WordHashCommonBackendCPUInstructions (Instruction Rep)
open WordHashCommonBackendCPUStorage (address)

inductive Program (dataWidth : Nat) where
  | skip
  | instruction (code : Instruction dataWidth)
  | sequence (first second : Program dataWidth)
  | branch (comparison : WordHashCommonPrimitive.Comparison) (left right : CPURegister) (yes no : Program dataWidth)

def logical {dataWidth : Nat} : Program dataWidth → State dataWidth → State dataWidth × Nat
  | .skip,state => (state,0)
  | .instruction code,state => (WordHashCommonBackendCPUInstructions.logical code state,1)
  | .sequence first second,state =>
    let before:=logical first state
    let after:=logical second before.1
    (after.1,before.2+after.2)
  | .branch comparison left right yes no,state =>
    let selected:=if WordHashCommonPrimitive.compare comparison (get state left) (get state right)
      then logical yes state else logical no state
    (selected.1,1+selected.2)

def Safe {dataWidth : Nat} : Program dataWidth → State dataWidth → Prop
  | .skip,_ => True
  | .instruction code,state => WordHashCommonBackendCPUInstructions.Safe code state
  | .sequence first second,state => Safe first state ∧ Safe second (logical first state).1
  | .branch comparison left right yes no,state =>
    if WordHashCommonPrimitive.compare comparison (get state left) (get state right) then Safe yes state else Safe no state

def comparisonPrefix (dataWidth : Nat) (left right : CPURegister) : WordHashCommonPrimitive.Program (layout dataWidth budget) :=
  WordHashCommonPrimitive.block [
    .literal .x (address dataWidth left),.load .y .x,.literal .x (address dataWidth right),.load .z .x]

theorem comparison_memory (dataWidth : Nat) (left right : CPURegister)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute (comparisonPrefix dataWidth left right) machine).1.memory=machine.memory := rfl

theorem comparison_values (dataWidth : Nat) (left right : CPURegister)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute (comparisonPrefix dataWidth left right) machine).1.registers .y=machine.memory (address dataWidth left) ∧
    (WordHashCommonPrimitive.execute (comparisonPrefix dataWidth left right) machine).1.registers .z=machine.memory (address dataWidth right) := ⟨rfl,rfl⟩

theorem comparison_count (dataWidth : Nat) (left right : CPURegister)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute (comparisonPrefix dataWidth left right) machine).2.length=4 := rfl

theorem comparison_select (dataWidth : Nat) (comparison : WordHashCommonPrimitive.Comparison) (left right : CPURegister)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth machine.memory state) :
    WordHashCommonPrimitive.compare comparison
      ((WordHashCommonPrimitive.execute (comparisonPrefix dataWidth left right) machine).1.registers .y)
      ((WordHashCommonPrimitive.execute (comparisonPrefix dataWidth left right) machine).1.registers .z)=
      WordHashCommonPrimitive.compare comparison (get state left) (get state right) := by
  rw [(comparison_values dataWidth left right machine).1,(comparison_values dataWidth left right machine).2,
    represented.bank left,represented.bank right]

def compile {dataWidth : Nat} : Program dataWidth → WordHashCommonPrimitive.Program (layout dataWidth budget)
  | .skip => .skip
  | .instruction code => WordHashCommonBackendCPUInstructions.program code
  | .sequence first second => .sequence (compile first) (compile second)
  | .branch comparison left right yes no => .sequence (comparisonPrefix dataWidth left right)
      (.branch comparison .y .z (compile yes) (compile no))

theorem correct_cost (dataWidth : Nat) (program : Program dataWidth)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth machine.memory state) (safe : Safe program state) :
    Rep dataWidth (WordHashCommonPrimitive.execute (compile program) machine).1.memory (logical program state).1 ∧
    (WordHashCommonPrimitive.execute (compile program) machine).2.length≤8*(logical program state).2 := by
  induction program generalizing machine state with
  | skip => exact ⟨represented,Nat.le_refl 0⟩
  | instruction code =>
    exact ⟨WordHashCommonBackendCPUInstructions.execute_rep dataWidth code machine state represented safe,
      (Nat.le_of_eq (WordHashCommonBackendCPUInstructions.execute_charge dataWidth code machine)).trans
        (WordHashCommonBackendCPUInstructions.charge_bound dataWidth code)⟩
  | sequence first second ihf ihs =>
    have before:=ihf machine state represented safe.1
    have after:=ihs (WordHashCommonPrimitive.execute (compile first) machine).1 (logical first state).1 before.1 safe.2
    refine ⟨after.1,?_⟩
    change ((WordHashCommonPrimitive.execute (compile first) machine).2++
      (WordHashCommonPrimitive.execute (compile second) (WordHashCommonPrimitive.execute (compile first) machine).1).2).length≤
      8*((logical first state).2+(logical second (logical first state).1).2)
    rw [List.length_append,Nat.mul_add]
    exact Nat.add_le_add before.2 after.2
  | branch comparison left right yes no ihy ihn =>
    let staged:=WordHashCommonPrimitive.execute (comparisonPrefix dataWidth left right) machine
    have memorySame : staged.1.memory=machine.memory := comparison_memory dataWidth left right machine
    have stagedRep : Rep dataWidth staged.1.memory state := by rw [memorySame];exact represented
    have selected:=comparison_select dataWidth comparison left right machine state represented
    have prefixCount : staged.2.length=4 := comparison_count dataWidth left right machine
    change Rep dataWidth
      (if WordHashCommonPrimitive.compare comparison (staged.1.registers .y) (staged.1.registers .z) then
        WordHashCommonPrimitive.execute (compile yes) staged.1 else WordHashCommonPrimitive.execute (compile no) staged.1).1.memory
      (logical (.branch comparison left right yes no) state).1 ∧
      (staged.2++WordHashCommonPrimitive.comparisonEvent comparison::
        (if WordHashCommonPrimitive.compare comparison (staged.1.registers .y) (staged.1.registers .z) then
          WordHashCommonPrimitive.execute (compile yes) staged.1 else WordHashCommonPrimitive.execute (compile no) staged.1).2).length≤
        8*(logical (.branch comparison left right yes no) state).2
    rw [selected]
    cases choice : WordHashCommonPrimitive.compare comparison (get state left) (get state right) with
    | false =>
      have allowed : Safe no state := by simpa only [Safe,choice,Bool.false_eq_true,ite_false] using safe
      have tail:=ihn staged.1 state stagedRep allowed
      have bound:=tail.2
      simpa only [logical,choice,Bool.false_eq_true,ite_false,List.length_append,List.length_cons,prefixCount] using
        And.intro tail.1 (show staged.2.length+(1+(WordHashCommonPrimitive.execute (compile no) staged.1).2.length)≤8*(1+(logical no state).2) from by rw [prefixCount];omega)
    | true =>
      have allowed : Safe yes state := by simpa only [Safe,choice,ite_true] using safe
      have tail:=ihy staged.1 state stagedRep allowed
      have bound:=tail.2
      simpa only [logical,choice,ite_true,List.length_append,List.length_cons,prefixCount] using
        And.intro tail.1 (show staged.2.length+(1+(WordHashCommonPrimitive.execute (compile yes) staged.1).2.length)≤8*(1+(logical yes state).2) from by rw [prefixCount];omega)

def ownedCopies (dataWidth : Nat) : List WordHashCallerIngress.Source → Program dataWidth
  | [] => .skip
  | source::rest => .sequence
      (.instruction (.move (.owned source) (WordHashCommonBackendCPUOwnedCopies.incomingRegister source)))
      (ownedCopies dataWidth rest)

theorem owned_copies_logical (dataWidth : Nat) (sources : List WordHashCallerIngress.Source) (state : State dataWidth) :
    logical (ownedCopies dataWidth sources) state=WordHashCommonBackendOwnedCaller.copies dataWidth sources state := by
  induction sources generalizing state with
  | nil => rfl
  | cons source rest ih =>
    change ((logical (ownedCopies dataWidth rest) (WordHashCommonBackendOwnedCaller.capture dataWidth source state).1).1,
      1+(logical (ownedCopies dataWidth rest) (WordHashCommonBackendOwnedCaller.capture dataWidth source state).1).2)=_
    rw [ih]
    rfl

theorem owned_copies_safe (dataWidth : Nat) (sources : List WordHashCallerIngress.Source) (state : State dataWidth) :
    Safe (ownedCopies dataWidth sources) state := by
  induction sources generalizing state with
  | nil => trivial
  | cons source rest ih => exact ⟨True.intro,ih _⟩

theorem initialized_owned_copies (dataWidth : Nat) (sources : List WordHashCallerIngress.Source) (state : State dataWidth)
    (hardware : WordHashCommonPrimitive.Bank (layout dataWidth budget)) :
    let machine : WordHashCommonPrimitive.Machine (layout dataWidth budget):=
      ⟨(WordHashCommonBackendCPUStorage.install dataWidth state (WordHashCommonBackendCPULenses.memory state)).1,hardware⟩
    Rep dataWidth (WordHashCommonPrimitive.execute (compile (ownedCopies dataWidth sources)) machine).1.memory
      (WordHashCommonBackendOwnedCaller.copies dataWidth sources state).1 ∧
    (WordHashCommonPrimitive.execute (compile (ownedCopies dataWidth sources)) machine).2.length≤8*sources.length := by
  have checked:=correct_cost dataWidth (ownedCopies dataWidth sources)
    ⟨(WordHashCommonBackendCPUStorage.install dataWidth state (WordHashCommonBackendCPULenses.memory state)).1,hardware⟩
    state (WordHashCommonBackendCPUInstructions.installed_rep dataWidth state) (owned_copies_safe dataWidth sources state)
  rw [owned_copies_logical,WordHashCommonBackendOwnedCaller.copies_count] at checked
  exact checked

end DynamicLexBFS.WordHashCommonBackendCPUProgram
