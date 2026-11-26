module
public import WordHashCommonWord
public import WordHashPreparationShape

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonLayout
open WordHashLookupPacket (Word word word_value)

def fieldIndex : WordHashFrameReadProgram.Field → Nat
  | .tag => 0 | .source => 1 | .destination => 2 | .oldCapacity => 3 | .newCapacity => 4
  | .firstReserved => 5 | .secondReserved => 6 | .head => 7 | .count => 8 | .otherHead => 9
  | .otherCount => 10 | .firstBits => 11 | .firstSalt => 12 | .secondBits => 13 | .secondSalt => 14

def registerIndex : WordHashScalarLanguage.Reg → Nat
  | .control => 0 | .fuel => 1 | .cursor => 2 | .query => 3 | .nodeTag => 4
  | .key => 5 | .value => 6 | .next => 7 | .answerTag => 8 | .answer => 9

def metaIndex : WordHashWordProgram.Meta → Nat
  | .start => 0 | .capacity => 1 | .initialized => 2 | .live => 3

def locationIndex : WordHashCallerIR.Location → Nat
  | .frame bank field => (match bank with | .current => 0 | .saved => 15 | .returned => 30)+fieldIndex field
  | .packet saved field => (if saved then 55 else 45)+registerIndex field
  | .argument field => 65+metaIndex field
  | .input field => 69+metaIndex field
  | .context field => 73+metaIndex field
  | .parameter field => match field with | .bits => 77 | .salt => 78

def decodeLocation (index : Nat) : WordHashCallerIR.Location :=
  (WordHashCallerLayout.locations[index]?).getD (.argument .start)

theorem location_bound (location : WordHashCallerIR.Location) : locationIndex location<79 := by
  cases location with
  | frame bank field => cases bank <;> cases field <;> decide
  | packet saved field => cases saved <;> cases field <;> decide
  | argument field | input field | context field => cases field <;> decide
  | parameter field => cases field <;> decide

theorem location_roundtrip (location : WordHashCallerIR.Location) : decodeLocation (locationIndex location)=location := by
  cases location with
  | frame bank field => cases bank <;> cases field <;> decide
  | packet saved field => cases saved <;> cases field <;> decide
  | argument field | input field | context field => cases field <;> decide
  | parameter field => cases field <;> decide

theorem location_injective {left right : WordHashCallerIR.Location} (same : locationIndex left=locationIndex right) : left=right := by
  have h:=congrArg decodeLocation same
  simpa only [location_roundtrip] using h

-- One common word format and disjoint finite intervals. This per-invocation
-- layout does not yet encode the enclosing controller continuations.
structure Layout where
  dataWidth : Nat
  addressWidth : Nat
  slots : Nat
  length : Nat

def width (layout : Layout) : Nat := 100+layout.dataWidth+layout.addressWidth+6*layout.length+layout.slots
def heapEnd (layout : Layout) : Nat := 2^layout.dataWidth
def codeBase (layout : Layout) : Nat := heapEnd layout
def registerBase (layout : Layout) : Nat := codeBase layout+6*layout.length
def scratchBase (layout : Layout) : Nat := registerBase layout+79
def controlBase (layout : Layout) : Nat := scratchBase layout+layout.slots+1
def past (layout : Layout) : Nat := controlBase layout+4
def privateWords (layout : Layout) : Nat := 6*layout.length+layout.slots+84

theorem data_width (layout : Layout) : layout.dataWidth≤width layout := by unfold width;omega
theorem control_width (layout : Layout) : layout.addressWidth≤width layout := by unfold width;omega

theorem past_eq (layout : Layout) : past layout=heapEnd layout+privateWords layout := by
  unfold past controlBase scratchBase registerBase codeBase privateWords
  omega

theorem fits (layout : Layout) : past layout<2^(width layout) := by
  let extra:=privateWords layout
  let pad:=layout.addressWidth+6*layout.length+layout.slots+100
  have hp : extra+2≤pad := by dsimp only [extra,pad,privateWords];omega
  have hsmall:=WordHashCompiledDispatch.power_room (extra+1)
  have hmono:=WordHashCommonWord.power_mono hp
  have he : extra+1<2^pad := Nat.lt_of_lt_of_le hsmall hmono
  have hpos:=Nat.two_pow_pos layout.dataWidth
  have hm:=Nat.mul_lt_mul_of_pos_left he hpos
  have hbase : 1≤2^layout.dataWidth := by omega
  have hmul:=Nat.mul_le_mul_right extra hbase
  simp only [Nat.one_mul] at hmul
  have hw : width layout=layout.dataWidth+pad := by dsimp only [width,pad];omega
  rw [past_eq,hw,Nat.pow_add]
  change 2^layout.dataWidth+extra<2^layout.dataWidth*2^pad
  rw [Nat.mul_add,Nat.mul_one] at hm
  omega

def codeAddress (layout : Layout) (pc field : Nat) : Word (width layout) := word (width layout) (codeBase layout+6*pc+field)
def registerAddress (layout : Layout) (location : WordHashCallerIR.Location) : Word (width layout) :=
  word (width layout) (registerBase layout+locationIndex location)
def scratchAddress (layout : Layout) (index : Fin (layout.slots+1)) : Word (width layout) :=
  word (width layout) (scratchBase layout+index.val)
def controlAddress (layout : Layout) (field : Nat) : Word (width layout) := word (width layout) (controlBase layout+field)

theorem code_value (layout : Layout) (pc field : Nat) (hp : pc<layout.length) (hf : field<6) :
    (codeAddress layout pc field).val=codeBase layout+6*pc+field := by
  apply word_value
  have h:=fits layout
  unfold past controlBase scratchBase registerBase at h
  omega

theorem register_value (layout : Layout) (location : WordHashCallerIR.Location) :
    (registerAddress layout location).val=registerBase layout+locationIndex location := by
  apply word_value
  have h:=fits layout
  have hl:=location_bound location
  unfold past controlBase scratchBase at h
  omega

theorem scratch_value (layout : Layout) (index : Fin (layout.slots+1)) :
    (scratchAddress layout index).val=scratchBase layout+index.val := by
  apply word_value
  have h:=fits layout
  have hi:=index.isLt
  unfold past controlBase at h
  omega

theorem control_value (layout : Layout) (field : Nat) (hf : field<4) :
    (controlAddress layout field).val=controlBase layout+field := by
  apply word_value
  have h:=fits layout
  unfold past at h
  omega

inductive Region where
  | heap | code | registers | scratch | control
  deriving DecidableEq

def interval (layout : Layout) : Region → Nat × Nat
  | .heap => (0,heapEnd layout)
  | .code => (codeBase layout,registerBase layout)
  | .registers => (registerBase layout,scratchBase layout)
  | .scratch => (scratchBase layout,controlBase layout)
  | .control => (controlBase layout,past layout)

def Within (layout : Layout) (region : Region) (address : Word (width layout)) : Prop :=
  (interval layout region).1≤address.val ∧ address.val<(interval layout region).2

theorem separated (layout : Layout) (left right : Region) (different : left≠right) (address : Word (width layout))
    (hl : Within layout left address) (hr : Within layout right address) : False := by
  cases left <;> cases right <;>
    dsimp only [Within,interval,past,controlBase,scratchBase,registerBase,codeBase] at hl hr
  all_goals first | exact different rfl | omega

theorem code_within (layout : Layout) (pc field : Nat) (hp : pc<layout.length) (hf : field<6) :
    Within layout .code (codeAddress layout pc field) := by
  dsimp only [Within,interval]
  rw [code_value layout pc field hp hf]
  unfold registerBase
  constructor <;> omega

theorem register_within (layout : Layout) (location : WordHashCallerIR.Location) :
    Within layout .registers (registerAddress layout location) := by
  dsimp only [Within,interval]
  rw [register_value]
  have h:=location_bound location
  unfold scratchBase
  constructor <;> omega

theorem scratch_within (layout : Layout) (index : Fin (layout.slots+1)) :
    Within layout .scratch (scratchAddress layout index) := by
  dsimp only [Within,interval]
  rw [scratch_value]
  have h:=index.isLt
  unfold controlBase
  constructor <;> omega

theorem control_within (layout : Layout) (field : Nat) (hf : field<4) :
    Within layout .control (controlAddress layout field) := by
  dsimp only [Within,interval]
  rw [control_value layout field hf]
  unfold past
  constructor <;> omega

theorem register_address_injective (layout : Layout) {left right : WordHashCallerIR.Location}
    (same : registerAddress layout left=registerAddress layout right) : left=right := by
  have h:=congrArg Fin.val same
  rw [register_value,register_value] at h
  exact location_injective (by omega)

def ABI (dataWidth : Nat) (code : WordHashMachineABI.Code) : Layout :=
  let program:=WordHashCompiledBody.compile dataWidth code
  ⟨dataWidth,WordHashCompiledDispatch.addressWidth program,WordHashCompiledBody.need code,WordHashCodeCompile.size program⟩

theorem ABI_width (dataWidth : Nat) (code : WordHashMachineABI.Code) :
    width (ABI dataWidth code)=2*dataWidth+
      7*WordHashPreparationShape.size (WordHashPreparationShape.sourceShape code)+WordHashCompiledBody.need code+108 := by
  have hs:=(WordHashPreparationShape.shape_metrics (WordHashCompiledBody.compile dataWidth code)).1
  rw [WordHashPreparationShape.compile_shape] at hs
  simp only [ABI,width,WordHashCompiledDispatch.addressWidth,hs]
  omega

theorem ABI_private (dataWidth : Nat) (code : WordHashMachineABI.Code) :
    privateWords (ABI dataWidth code)=6*WordHashPreparationShape.size (WordHashPreparationShape.sourceShape code)+WordHashCompiledBody.need code+84 := by
  have hs:=(WordHashPreparationShape.shape_metrics (WordHashCompiledBody.compile dataWidth code)).1
  rw [WordHashPreparationShape.compile_shape] at hs
  simp only [ABI,privateWords,hs]

end DynamicLexBFS.WordHashCommonLayout
