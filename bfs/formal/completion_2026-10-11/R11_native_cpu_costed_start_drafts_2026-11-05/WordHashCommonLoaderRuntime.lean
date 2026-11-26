module
public import WordHashCommonLoaderPlan

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonLoaderRuntime
open WordHashCommonLayout (Layout width)
open WordHashCommonLoaderPlan (Op register)
open WordHashCommonMetadataMachine (State Program)

def instruction (cfg : Layout) : Op→Program cfg
  | .literal destination value => .core (.atom (.literal (register destination) (WordHashLookupPacket.word (width cfg) value)))
  | .base destination => .readBase (register destination)
  | .mask destination => .readMask (register destination)
  | .add destination => .core (.atom (.binary .add (register destination) (register destination) .z))
  | .bitAnd destination => .core (.atom (.binary .bitAnd (register destination) (register destination) .z))
  | .store => .core (.atom (.store .x .y))

def program (cfg : Layout) : List Op→Program cfg
  | [] => .core .skip
  | op::rest => .sequence (instruction cfg op) (program cfg rest)

def run (cfg : Layout) (plan : List Op) (state : State cfg) := WordHashCommonMetadataMachine.run (program cfg plan) state

def charge (cfg : Layout) (plan : List Op) (state : State cfg) := (WordHashCommonMetadataMachine.execute (program cfg plan) state).2.length

theorem instruction_correct_cost (cfg : Layout) (op : Op) (state : State cfg) :
    WordHashCommonMetadataMachine.run (instruction cfg op) state=WordHashCommonLoaderPlan.step op state ∧
      (WordHashCommonMetadataMachine.execute (instruction cfg op) state).2.length=1 := by
  cases op <;> exact ⟨rfl,rfl⟩

theorem erasure (cfg : Layout) (plan : List Op) (state : State cfg) :
    (WordHashCommonLoaderPlan.execute plan state).1=run cfg plan state := by
  induction plan generalizing state with
  | nil => rfl
  | cons op rest ih =>
    simp only [WordHashCommonLoaderPlan.execute,run,program,WordHashCommonMetadataMachine.run,
      (instruction_correct_cost cfg op state).1,ih]

theorem profile_erasure (cfg : Layout) (plan : List Op) (state : State cfg) :
    (WordHashCommonMetadataMachine.execute (program cfg plan) state).1=run cfg plan state :=
  WordHashCommonMetadataMachine.execute_erasure _ _

theorem charge_exact (cfg : Layout) (plan : List Op) (state : State cfg) : charge cfg plan state=plan.length := by
  induction plan generalizing state with
  | nil => rfl
  | cons op rest ih =>
    simp only [charge,program,WordHashCommonMetadataMachine.execute,List.length_append,List.length_cons]
    rw [(instruction_correct_cost cfg op state).2]
    have tail:=ih (WordHashCommonMetadataMachine.execute (instruction cfg op) state).1
    change 1+charge cfg rest _=rest.length+1
    omega

end DynamicLexBFS.WordHashCommonLoaderRuntime
