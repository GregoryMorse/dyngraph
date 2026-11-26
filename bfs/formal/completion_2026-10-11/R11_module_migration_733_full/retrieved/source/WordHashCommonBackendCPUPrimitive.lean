module
public import WordHashCommonBackendCPUProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPrimitive
open WordHashLookupPacket (Word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (CPURegister State)
open WordHashCommonBackendCPULenses (get)
open WordHashCommonBackendCPUInstructions (Rep)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def project {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg) : WordHashCommonMetadataMachine.State cfg :=
  state.current.control.bank.bank.backend.machine

def lift {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (next : WordHashCommonMetadataMachine.State cfg) : WordHashCommonBackendOwnedCaller.CoreState cfg :=
  {state with current:={state.current with control:={state.current.control with
    bank:={state.current.control.bank with bank:={state.current.control.bank.bank with
      backend:={state.current.control.bank.bank.backend with machine:=next}}}}}}

def metadataRegister (register : WordHashCommonMetadataMachine.PrivateRegister) : CPURegister :=
  .existing (.existing (.existing (.existing (.existing (.existing register)))))

def ordinary (register : WordHashCommonPrimitive.Register) : CPURegister := metadataRegister (.ordinary register)

theorem project_lift {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (next : WordHashCommonMetadataMachine.State cfg) : project (lift state next)=next := rfl

theorem lift_project {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg) : lift state (project state)=state := rfl

theorem lift_lift {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (first second : WordHashCommonMetadataMachine.State cfg) : lift (lift state first) second=lift state second := rfl

theorem memory_project {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg) :
    WordHashCommonBackendCPULenses.memory state=(project state).core.memory := rfl

theorem get_metadata {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (register : WordHashCommonMetadataMachine.PrivateRegister) :
    get state (metadataRegister register)=WordHashCommonBackendCPULenses.metaGet (project state) register := by cases register <;> rfl

theorem get_ordinary {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (register : WordHashCommonPrimitive.Register) : get state (ordinary register)=(project state).core.registers register := rfl

def atom {dataWidth : Nat} : WordHashCommonPrimitive.Atom (layout dataWidth budget) → WordHashCommonBackendCPUInstructions.Instruction dataWidth
  | .literal destination value => .literal (ordinary destination) value
  | .move destination source => .move (ordinary destination) (ordinary source)
  | .binary operation destination left right => .binary operation (ordinary destination) (ordinary left) (ordinary right)
  | .load destination location => .load (ordinary destination) (ordinary location)
  | .store location source => .store (ordinary location) (ordinary source)

theorem logical_atom (dataWidth : Nat) (code : WordHashCommonPrimitive.Atom (layout dataWidth budget)) (state : State dataWidth) :
    WordHashCommonBackendCPUInstructions.logical (atom code) state=
      lift state {(project state) with core:=WordHashCommonPrimitive.atom code (project state).core} := by cases code <;> rfl

theorem atom_count_positive (dataWidth : Nat) (code : WordHashCommonPrimitive.Atom (layout dataWidth budget))
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    1≤(WordHashCommonPrimitive.execute (.atom code) machine).2.length := by
  cases code with
  | binary operation destination left right =>
    cases operation <;> simp only [WordHashCommonPrimitive.execute,WordHashCommonPrimitive.events_length,WordHashCommonPrimitive.atomBound] <;> decide
  | literal | move | load | store => simp only [WordHashCommonPrimitive.execute,WordHashCommonPrimitive.events_length,WordHashCommonPrimitive.atomBound] <;> decide

def translate {dataWidth : Nat} : WordHashCommonPrimitive.Program (layout dataWidth budget) → WordHashCommonBackendCPUProgram.Program dataWidth
  | .skip => .skip
  | .atom code => .instruction (atom code)
  | .sequence first second => .sequence (translate first) (translate second)
  | .branch comparison left right yes no => .branch comparison (ordinary left) (ordinary right) (translate yes) (translate no)

theorem effects_charge (dataWidth : Nat) (program : WordHashCommonPrimitive.Program (layout dataWidth budget)) (state : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (translate program) state).1=
      lift state {(project state) with core:=(WordHashCommonPrimitive.execute program (project state).core).1} ∧
    (WordHashCommonBackendCPUProgram.logical (translate program) state).2≤
      (WordHashCommonPrimitive.execute program (project state).core).2.length := by
  induction program generalizing state with
  | skip => exact ⟨rfl,Nat.le_refl 0⟩
  | atom code => exact ⟨logical_atom dataWidth code state,atom_count_positive dataWidth code (project state).core⟩
  | sequence first second ihf ihs =>
    have before:=ihf state
    have after:=ihs (WordHashCommonBackendCPUProgram.logical (translate first) state).1
    constructor
    · change (WordHashCommonBackendCPUProgram.logical (translate second)
        (WordHashCommonBackendCPUProgram.logical (translate first) state).1).1=_
      simpa only [before.1,project_lift,lift_lift,WordHashCommonPrimitive.execute] using after.1
    · change (WordHashCommonBackendCPUProgram.logical (translate first) state).2+
        (WordHashCommonBackendCPUProgram.logical (translate second) (WordHashCommonBackendCPUProgram.logical (translate first) state).1).2≤
        ((WordHashCommonPrimitive.execute first (project state).core).2++
          (WordHashCommonPrimitive.execute second (WordHashCommonPrimitive.execute first (project state).core).1).2).length
      rw [List.length_append]
      have bound:=after.2
      rw [before.1,project_lift] at bound
      rw [before.1]
      exact Nat.add_le_add before.2 bound
  | branch comparison left right yes no ihy ihn =>
    cases choice : WordHashCommonPrimitive.compare comparison ((project state).core.registers left) ((project state).core.registers right) with
    | false =>
      have tail:=ihn state
      have bound:=tail.2
      simp only [translate,WordHashCommonBackendCPUProgram.logical,get_ordinary,WordHashCommonPrimitive.execute,
        choice,Bool.false_eq_true,ite_false,List.length_cons]
      exact ⟨tail.1,by omega⟩
    | true =>
      have tail:=ihy state
      have bound:=tail.2
      simp only [translate,WordHashCommonBackendCPUProgram.logical,get_ordinary,WordHashCommonPrimitive.execute,
        choice,ite_true,List.length_cons]
      exact ⟨tail.1,by omega⟩

theorem correct_cost (dataWidth : Nat) (program : WordHashCommonPrimitive.Program (layout dataWidth budget))
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth machine.memory state) (safe : WordHashCommonBackendCPUProgram.Safe (translate program) state) :
    Rep dataWidth (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (translate program)) machine).1.memory
      (lift state {(project state) with core:=(WordHashCommonPrimitive.execute program (project state).core).1}) ∧
    (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (translate program)) machine).2.length≤
      8*(WordHashCommonPrimitive.execute program (project state).core).2.length := by
  have translated:=effects_charge dataWidth program state
  have checked:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (translate program) machine state represented safe
  exact ⟨by simpa only [translated.1] using checked.1,Nat.le_trans checked.2 (Nat.mul_le_mul_left 8 translated.2)⟩

theorem initialized_correct_cost (dataWidth : Nat) (program : WordHashCommonPrimitive.Program (layout dataWidth budget)) (state : State dataWidth)
    (hardware : WordHashCommonPrimitive.Bank (layout dataWidth budget))
    (safe : WordHashCommonBackendCPUProgram.Safe (translate program) state) :
    let machine : WordHashCommonPrimitive.Machine (layout dataWidth budget):=
      ⟨(WordHashCommonBackendCPUStorage.install dataWidth state (WordHashCommonBackendCPULenses.memory state)).1,hardware⟩
    Rep dataWidth (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (translate program)) machine).1.memory
      (lift state {(project state) with core:=(WordHashCommonPrimitive.execute program (project state).core).1}) ∧
    (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (translate program)) machine).2.length≤
      8*(WordHashCommonPrimitive.execute program (project state).core).2.length :=
  correct_cost dataWidth program _ state (WordHashCommonBackendCPUInstructions.installed_rep dataWidth state) safe

end DynamicLexBFS.WordHashCommonBackendCPUPrimitive
