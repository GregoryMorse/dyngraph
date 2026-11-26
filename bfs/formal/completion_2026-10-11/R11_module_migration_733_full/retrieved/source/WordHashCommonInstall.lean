module
public import WordHashCommonStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonInstall
open WordHashLookupPacket (Word)
open WordHashCommonLayout (Layout width codeAddress)
open WordHashCommonRAM (Memory Typed Rep write)
open WordHashCommonCode (Fields Loaded encode)

def field {layout : Layout} (fields : Fields layout) : Nat → Word (width layout)
  | 0 => fields.tag
  | 1 => fields.a
  | 2 => fields.b
  | 3 => fields.c
  | 4 => fields.d
  | _ => fields.next

-- Six actual common-word writes install an instruction in shared memory.
def installFields (layout : Layout) (memory : Memory layout) (pc : Nat) (fields : Fields layout) : Nat → Memory layout
  | 0 => memory
  | n+1 => write (installFields layout memory pc fields n) (codeAddress layout pc n) (field fields n)

def installCell (layout : Layout) (memory : Memory layout) (pc : Nat)
    (cell : WordHashWideMachine.Cell layout.dataWidth layout.addressWidth) : Memory layout :=
  installFields layout memory pc (encode layout cell) 6

theorem address_injective (layout : Layout) {pc other left right : Nat}
    (hp : pc<layout.length) (ho : other<layout.length) (hl : left<6) (hr : right<6)
    (same : codeAddress layout pc left=codeAddress layout other right) : pc=other ∧ left=right := by
  have hv:=congrArg (fun value : Word (width layout)=>value.val) same
  rw [WordHashCommonLayout.code_value layout pc left hp hl,WordHashCommonLayout.code_value layout other right ho hr] at hv
  omega

theorem installed_read (layout : Layout) (memory : Memory layout) (pc : Nat) (fields : Fields layout)
    (hp : pc<layout.length) (n : Nat) (hn : n≤6) (index : Nat) (hi : index<n) :
    installFields layout memory pc fields n (codeAddress layout pc index)=field fields index := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [installFields]
    by_cases same : index=n
    · subst index
      exact WordHashCommonRAM.write_same _ _ _
    · rw [WordHashCommonRAM.write_other]
      · exact ih (by omega) (by omega)
      · intro he
        exact same (address_injective layout hp hp (by omega) (by omega) he).2

theorem installed_outside (layout : Layout) (memory : Memory layout) (pc : Nat) (fields : Fields layout)
    (n : Nat) (target : Word (width layout)) (outside : ∀ index,index<n → target≠codeAddress layout pc index) :
    installFields layout memory pc fields n target=memory target := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [installFields,WordHashCommonRAM.write_other _ _ _ _ (outside n (by omega))]
    exact ih (fun index hi=>outside index (by omega))

theorem write_code_rep {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (pc index : Nat) (hp : pc<layout.length) (hi : index<6) (value : Word (width layout)) :
    Rep layout (write memory (codeAddress layout pc index) value) state := by
  have hc:=WordHashCommonLayout.code_within layout pc index hp hi
  constructor
  · intro address
    rw [WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonRAM.region_ne layout (by decide) _ _ (WordHashCommonRAM.data_within _ _) hc)]
    exact h.heap address
  · intro location
    rw [WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonRAM.region_ne layout (by decide) _ _ (WordHashCommonLayout.register_within _ _) hc)]
    exact h.registers location
  · intro index
    rw [WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonRAM.region_ne layout (by decide) _ _ (WordHashCommonLayout.scratch_within _ _) hc)]
    exact h.scratch index
  · rw [WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonRAM.region_ne layout (by decide) _ _ (WordHashCommonLayout.control_within _ _ (by decide)) hc)]
    exact h.pc

theorem installed_rep {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (pc : Nat) (fields : Fields layout) (hp : pc<layout.length) (n : Nat) (hn : n≤6) :
    Rep layout (installFields layout memory pc fields n) state := by
  induction n with
  | zero => exact h
  | succ n ih => exact write_code_rep (ih (by omega)) pc n hp (by omega) (field fields n)

theorem cell_loaded (layout : Layout) (memory : Memory layout) (pc : Nat)
    (cell : WordHashWideMachine.Cell layout.dataWidth layout.addressWidth) (hp : pc<layout.length) :
    Loaded layout (installCell layout memory pc cell) pc cell := by
  constructor
  · exact installed_read layout memory pc (encode layout cell) hp 6 (by decide) 0 (by decide)
  · exact installed_read layout memory pc (encode layout cell) hp 6 (by decide) 1 (by decide)
  · exact installed_read layout memory pc (encode layout cell) hp 6 (by decide) 2 (by decide)
  · exact installed_read layout memory pc (encode layout cell) hp 6 (by decide) 3 (by decide)
  · exact installed_read layout memory pc (encode layout cell) hp 6 (by decide) 4 (by decide)
  · exact installed_read layout memory pc (encode layout cell) hp 6 (by decide) 5 (by decide)

theorem installed_step {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (cell : WordHashWideMachine.Cell layout.dataWidth layout.addressWidth) :
    Rep layout (WordHashCommonCode.step layout (installCell layout memory state.pc.val cell))
      (WordHashWideMachine.step (fun _=>cell) state) :=
  WordHashCommonStep.cell_correct (installed_rep h state.pc.val (encode layout cell) active 6 (by decide))
    active cell (cell_loaded layout memory state.pc.val cell active)

end DynamicLexBFS.WordHashCommonInstall
