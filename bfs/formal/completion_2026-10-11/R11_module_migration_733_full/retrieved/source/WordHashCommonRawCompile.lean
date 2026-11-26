module
public import WordHashCommonSourceTemplate

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonRawCompile
open WordHashLookupPacket (word)
open WordHashCommonSourceTemplate (Opcode Program instruction specialize)

inductive Cell where
  | halt
  | expression (opcode : Opcode) (next : Nat)
  | assign (location : WordHashCallerIR.Location) (next : Nat)
  | store (next : Nat)
  | jump (next : Nat)
  | branch (comparison : WordHashCompiledBody.Comparison) (yes no : Nat)

def cell (dataWidth addressWidth : Nat) : Cell → WordHashWideMachine.Cell dataWidth addressWidth
  | .halt => .halt
  | .expression opcode next => .expression (instruction dataWidth opcode) (word addressWidth next)
  | .assign location next => .assign location (word addressWidth next)
  | .store next => .store (word addressWidth next)
  | .jump next => .jump (word addressWidth next)
  | .branch comparison yes no => .branch comparison (word addressWidth yes) (word addressWidth no)

def size : Program → Nat
  | .skip => 1
  | .assign _ code | .store code => code.length+1
  | .sequence first second => size first+size second
  | .branch _ code yes no => code.length+1+size yes+size no

theorem size_specializes (dataWidth : Nat) (program : Program) :
    WordHashCodeCompile.size (specialize dataWidth program)=size program := by
  induction program <;> simp only [specialize,WordHashCodeCompile.size,size,List.length_map, *]

def expressions (start : Nat) : List Opcode → List Cell
  | [] => []
  | opcode::rest => .expression opcode (start+1)::expressions (start+1) rest

theorem expression_length (start : Nat) (code : List Opcode) : (expressions start code).length=code.length := by
  induction code generalizing start with
  | nil => rfl
  | cons opcode rest ih => simp only [expressions,List.length_cons,ih]

def compile (start exit : Nat) : Program → List Cell
  | .skip => [.jump exit]
  | .assign location code => expressions start code++[.assign location exit]
  | .store code => expressions start code++[.store exit]
  | .sequence first second => compile start (start+size first) first++compile (start+size first) exit second
  | .branch comparison code yes no => expressions start code++
      (.branch comparison (start+code.length+1) (start+code.length+1+size yes)::
        (compile (start+code.length+1) exit yes++compile (start+code.length+1+size yes) exit no))

theorem compile_length (start exit : Nat) (program : Program) : (compile start exit program).length=size program := by
  induction program generalizing start exit <;>
    simp only [compile,size,List.length_append,List.length_cons,List.length_nil,expression_length, *]
    <;> omega

theorem expressions_specialize (dataWidth addressWidth start : Nat) (code : List Opcode) :
    (expressions start code).map (cell dataWidth addressWidth)=
      WordHashWideCompile.expressions dataWidth addressWidth start (code.map (instruction dataWidth)) := by
  induction code generalizing start with
  | nil => rfl
  | cons opcode rest ih => simp only [expressions,List.map_cons,cell,WordHashWideCompile.expressions,ih]

theorem compile_specializes (dataWidth addressWidth start exit : Nat) (program : Program) :
    (compile start exit program).map (cell dataWidth addressWidth)=
      WordHashWideCompile.compile start (word addressWidth exit) (specialize dataWidth program) := by
  induction program generalizing start exit <;>
    simp only [compile,specialize,WordHashWideCompile.compile,List.map_append,List.map_cons,List.map_nil,
      expressions_specialize,cell,size_specializes,List.length_map, *]

def Targets (limit : Nat) : Cell → Prop
  | .halt => True
  | .expression _ next | .assign _ next | .store next | .jump next => next≤limit
  | .branch _ yes no => yes≤limit ∧ no≤limit

theorem expressions_targets (start limit : Nat) (code : List Opcode) (room : start+code.length≤limit) :
    ∀ entry,entry∈expressions start code → Targets limit entry := by
  induction code generalizing start with
  | nil => intro entry member;cases member
  | cons opcode rest ih =>
    intro entry member
    rcases List.mem_cons.mp member with same|later
    · subst entry
      dsimp only [Targets]
      simp only [List.length_cons] at room
      omega
    · exact ih (start+1) (by simp only [List.length_cons] at room;omega) entry later

theorem compile_targets (start exit limit : Nat) (program : Program)
    (stop : exit≤limit) (room : start+size program≤limit) :
    ∀ entry,entry∈compile start exit program → Targets limit entry := by
  induction program generalizing start exit with
  | skip =>
    intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    exact stop
  | assign location code =>
    intro entry member
    rcases List.mem_append.mp member with before|last
    · exact expressions_targets start limit code (by dsimp only [size] at room;omega) entry before
    · have same:=List.mem_singleton.mp last;subst entry;exact stop
  | store code =>
    intro entry member
    rcases List.mem_append.mp member with before|last
    · exact expressions_targets start limit code (by dsimp only [size] at room;omega) entry before
    · have same:=List.mem_singleton.mp last;subst entry;exact stop
  | sequence first second ihf ihs =>
    intro entry member
    rcases List.mem_append.mp member with before|later
    · exact ihf start (start+size first) (by dsimp only [size] at room;omega)
        (by dsimp only [size] at room;omega) entry before
    · exact ihs (start+size first) exit stop (by dsimp only [size] at room;omega) entry later
  | branch comparison code yes no ihy ihn =>
    intro entry member
    rcases List.mem_append.mp member with before|later
    · exact expressions_targets start limit code (by dsimp only [size] at room;omega) entry before
    · rcases List.mem_cons.mp later with same|after
      · subst entry
        dsimp only [Targets]
        dsimp only [size] at room
        constructor <;> omega
      · rcases List.mem_append.mp after with chosen|other
        · exact ihy (start+code.length+1) exit stop (by dsimp only [size] at room;omega) entry chosen
        · exact ihn (start+code.length+1+size yes) exit stop (by dsimp only [size] at room;omega) entry other

theorem family_size (entry : WordHashCommonFamily.Entry) :
    size (WordHashCommonSourceTemplate.family entry)=WordHashCommonSource.size (WordHashCommonFamily.source entry) := by
  rw [←size_specializes 0,WordHashCommonSourceTemplate.family_size]

theorem family_targets (entry : WordHashCommonFamily.Entry) :
    ∀ item,item∈compile 0 (size (WordHashCommonSourceTemplate.family entry)) (WordHashCommonSourceTemplate.family entry) →
      Targets (size (WordHashCommonSourceTemplate.family entry)) item :=
  compile_targets 0 _ _ _ (Nat.le_refl _) (by omega)

end DynamicLexBFS.WordHashCommonRawCompile
