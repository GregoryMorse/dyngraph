module
public import WordHashCommonGeneratedCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonSourceTemplate
open WordHashLookupPacket (word)
open WordHashMachineABI (Expr Code)

-- Width-independent programs retain raw literal integers. Specialization is
-- related to the existing compiler; its construction is not charged here.
inductive Opcode where
  | literal (destination value : Nat)
  | register (destination : Nat) (location : WordHashCallerIR.Location)
  | binary (operation : WordHashExpressionRegisters.Operation) (destination left right : Nat)
  | load (destination address : Nat)

def instruction (width : Nat) : Opcode → WordHashExpressionRegisters.Instruction width
  | .literal destination value => .literal destination (word width value)
  | .register destination location => .register destination location
  | .binary operation destination left right => .binary operation destination left right
  | .load destination address => .load destination address

inductive Program where
  | skip
  | assign (location : WordHashCallerIR.Location) (code : List Opcode)
  | store (code : List Opcode)
  | sequence (first second : Program)
  | branch (comparison : WordHashCompiledBody.Comparison) (code : List Opcode) (yes no : Program)

def specialize (width : Nat) : Program → WordHashCompiledBody.Program width
  | .skip => .skip
  | .assign location code => .assign location (code.map (instruction width))
  | .store code => .store (code.map (instruction width))
  | .sequence first second => .sequence (specialize width first) (specialize width second)
  | .branch comparison code yes no => .branch comparison (code.map (instruction width)) (specialize width yes) (specialize width no)

def combine (base : Nat) (operation : WordHashExpressionRegisters.Operation) (left right : List Opcode) : List Opcode :=
  (left++right)++[.binary operation base base (base+1)]

def expression (base : Nat) : Expr → List Opcode
  | .literal value => [.literal base value]
  | .input field => [.register base (.input field)]
  | .context field => [.register base (.context field)]
  | .parameter field => [.register base (.parameter field)]
  | .register field => [.register base (.packet false field)]
  | .frame field => [.register base (.frame .current field)]
  | .add left right => combine base .add (expression base left) (expression (base+1) right)
  | .subtract left right => combine base .subtract (expression base left) (expression (base+1) right)
  | .multiply left right => combine base .multiply (expression base left) (expression (base+1) right)
  | .load address => expression base address++[.load base base]

theorem expression_specializes (width base : Nat) (expr : Expr) :
    (expression base expr).map (instruction width)=WordHashExpressionRegisters.compile width base expr := by
  induction expr generalizing base <;>
    simp only [expression,combine,WordHashExpressionRegisters.compile,WordHashExpressionRegisters.combine,
      List.map_append,List.map_cons,List.map_nil,instruction, *]

def pair (left right : Expr) : List Opcode := expression 0 left++expression 1 right

theorem pair_specializes (width : Nat) (left right : Expr) :
    (pair left right).map (instruction width)=WordHashCompiledBody.pair width left right := by
  simp only [pair,List.map_append,expression_specializes,WordHashCompiledBody.pair]

def ABI : Code → Program
  | .skip => .skip
  | .assign field expr => .assign (.packet false field) (expression 0 expr)
  | .setContext field expr => .assign (.context field) (expression 0 expr)
  | .setParameter field expr => .assign (.parameter field) (expression 0 expr)
  | .setFrame field expr => .assign (.frame .current field) (expression 0 expr)
  | .store address value => .store (pair address value)
  | .sequence first second => .sequence (ABI first) (ABI second)
  | .branch test yes no => .branch (WordHashCompiledBody.testComparison test)
      (pair (WordHashCompiledBody.testLeft test) (WordHashCompiledBody.testRight test)) (ABI yes) (ABI no)

theorem ABI_specializes (width : Nat) (code : Code) : specialize width (ABI code)=WordHashCompiledBody.compile width code := by
  induction code <;> simp only [ABI,specialize,WordHashCompiledBody.compile,expression_specializes,
    pair_specializes,WordHashCompiledBody.testCode, *]

def callerExpression (base : Nat) : WordHashCallerIR.Expr → List Opcode
  | .literal value => [.literal base value]
  | .read location => [.register base location]

theorem caller_expression_specializes (width base : Nat) (expr : WordHashCallerIR.Expr) :
    (callerExpression base expr).map (instruction width)=WordHashCompiledCaller.expression width base expr := by
  cases expr <;> rfl

def callerPair (left right : WordHashCallerIR.Expr) : List Opcode := callerExpression 0 left++callerExpression 1 right

theorem caller_pair_specializes (width : Nat) (left right : WordHashCallerIR.Expr) :
    (callerPair left right).map (instruction width)=WordHashCompiledCaller.pair width left right := by
  simp only [callerPair,List.map_append,caller_expression_specializes,WordHashCompiledCaller.pair]

def caller : WordHashCallerIR.Code → Program
  | .skip => .skip
  | .assign location expr => .assign location (callerExpression 0 expr)
  | .sequence first second => .sequence (caller first) (caller second)
  | .branch test yes no => .branch (WordHashCompiledCaller.testComparison test)
      (callerPair (WordHashCompiledCaller.testLeft test) (WordHashCompiledCaller.testRight test)) (caller yes) (caller no)

theorem caller_specializes (width : Nat) (code : WordHashCallerIR.Code) : specialize width (caller code)=WordHashCompiledCaller.compile width code := by
  induction code <;> simp only [caller,specialize,WordHashCompiledCaller.compile,caller_expression_specializes,
    caller_pair_specializes,WordHashCompiledCaller.testCode, *]

def source : WordHashCommonSource.Source → Program
  | .ABI code => ABI code
  | .caller code => caller code

theorem source_specializes (width : Nat) (code : WordHashCommonSource.Source) :
    specialize width (source code)=WordHashCommonSource.compile width code := by
  cases code with
  | ABI code => exact ABI_specializes width code
  | caller code => exact caller_specializes width code

def family (entry : WordHashCommonFamily.Entry) : Program := source (WordHashCommonFamily.source entry)

theorem family_specializes (width : Nat) (entry : WordHashCommonFamily.Entry) :
    specialize width (family entry)=WordHashCommonSource.compile width (WordHashCommonFamily.source entry) :=
  source_specializes width _

theorem family_size (width : Nat) (entry : WordHashCommonFamily.Entry) :
    WordHashCodeCompile.size (specialize width (family entry))=WordHashCommonSource.size (WordHashCommonFamily.source entry) := by
  rw [family_specializes,WordHashCommonSource.compiled_size]

end DynamicLexBFS.WordHashCommonSourceTemplate
