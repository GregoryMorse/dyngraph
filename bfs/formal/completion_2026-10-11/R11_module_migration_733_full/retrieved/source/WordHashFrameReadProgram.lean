module
public import WordHashFrameCounters

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFrameReadProgram
open WordHashLookupPacket WordHashWordProgram WordHashFlatControl

-- Fifteen fixed word registers. A field write is one register move; sequencing
-- costs one, using the same convention as WordHashWordProgram.run.
inductive Field where
  | tag | source | destination | oldCapacity | newCapacity
  | firstReserved | secondReserved | head | count | otherHead | otherCount
  | firstBits | firstSalt | secondBits | secondSalt

def get {width : Nat} (frame : Frame width) : Field → Word width
  | .tag => frame.tag
  | .source => frame.source
  | .destination => frame.destination
  | .oldCapacity => frame.oldCapacity
  | .newCapacity => frame.newCapacity
  | .firstReserved => frame.firstReserved
  | .secondReserved => frame.secondReserved
  | .head => frame.head
  | .count => frame.count
  | .otherHead => frame.otherHead
  | .otherCount => frame.otherCount
  | .firstBits => frame.firstBits
  | .firstSalt => frame.firstSalt
  | .secondBits => frame.secondBits
  | .secondSalt => frame.secondSalt

def put {width : Nat} (frame : Frame width) (field : Field) (value : Word width) : Frame width :=
  match field with
  | .tag => {frame with tag:=value}
  | .source => {frame with source:=value}
  | .destination => {frame with destination:=value}
  | .oldCapacity => {frame with oldCapacity:=value}
  | .newCapacity => {frame with newCapacity:=value}
  | .firstReserved => {frame with firstReserved:=value}
  | .secondReserved => {frame with secondReserved:=value}
  | .head => {frame with head:=value}
  | .count => {frame with count:=value}
  | .otherHead => {frame with otherHead:=value}
  | .otherCount => {frame with otherCount:=value}
  | .firstBits => {frame with firstBits:=value}
  | .firstSalt => {frame with firstSalt:=value}
  | .secondBits => {frame with secondBits:=value}
  | .secondSalt => {frame with secondSalt:=value}

theorem get_put {width : Nat} (frame : Frame width) (field : Field) (value : Word width) :
    get (put frame field value) field=value := by cases field <;> rfl

abbrev Instruction := Field × Nat

def program : List Instruction :=
  [(.tag,0),(.source,1),(.destination,2),(.oldCapacity,3),(.newCapacity,4),
   (.firstReserved,5),(.secondReserved,6),(.head,7),(.count,8),(.otherHead,9),
   (.otherCount,10),(.firstBits,11),(.firstSalt,12),(.secondBits,13),(.secondSalt,14)]

-- A faithful finite-register extension of the existing word evaluator.
-- Each instruction executes its IR literal and load, then writes one frame
-- register. Input Machine is read-only; no heap-frame placement is assumed.
def execute {width : Nat} (context : Context width) (machine : Machine width) :
    List Instruction → Frame width → Frame width × Nat
  | [],frame => (frame,1)
  | instruction::rest,frame =>
    let loaded:=evaluate context machine (.load (.literal instruction.2))
    let next:=execute context machine rest (put frame instruction.1 loaded.1)
    (next.1,loaded.2+1+next.2+1)

theorem execute_cost {width : Nat} (context : Context width) (machine : Machine width)
    (instructions : List Instruction) (frame : Frame width) :
    (execute context machine instructions frame).2=4*instructions.length+1 := by
  induction instructions generalizing frame with
  | nil => rfl
  | cons instruction rest ih =>
    simp only [execute,evaluate,List.length_cons,ih]
    omega

theorem program_length : program.length=15 := rfl

theorem read_output {width : Nat} (context : Context width) (machine : Machine width) (frame : Frame width) :
    (execute context machine program frame).1=WordHashFrameCounters.snapshot machine.memory := by rfl

theorem read_cost {width : Nat} (context : Context width) (machine : Machine width) (frame : Frame width) :
    (execute context machine program frame).2=61 := by
  rw [execute_cost,program_length]

theorem read_independent_initial {width : Nat} (context : Context width) (machine : Machine width)
    (left right : Frame width) : execute context machine program left=execute context machine program right := by
  apply Prod.ext
  · rw [read_output,read_output]
  · rw [read_cost,read_cost]

def refresh {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) : Frame width × Nat :=
  let context : Context width:=⟨bank.headCount,bank.liveCount,word width 0,word width 0⟩
  let stored:=run context (WordHashFrameCounters.code destination) ⟨scratch,WordHashControlFrames.memory frame⟩
  let loaded:=execute context stored.1 program frame
  (loaded.1,stored.2+loaded.2)

theorem refresh_refinement {width : Nat} (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (hw : 14<2^width) :
    (refresh frame destination bank scratch).1=WordHashFrameCounters.update frame destination bank ∧
      (refresh frame destination bank scratch).2=68 := by
  have hs:=WordHashFrameCounters.program_refinement frame destination bank scratch hw
  unfold refresh
  dsimp only
  rw [read_output,read_cost,hs.2.1,hs.2.2]
  exact ⟨rfl,rfl⟩

theorem refresh_legacy {width : Nat} (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (hw : 14<2^width) :
    (refresh frame destination bank scratch).1=(WordHashFrameCounters.refresh frame destination bank scratch).1 ∧
      (refresh frame destination bank scratch).2=(WordHashFrameCounters.refresh frame destination bank scratch).2+60 := by
  have ha:=refresh_refinement frame destination bank scratch hw
  have hr:=WordHashFrameCounters.refresh_refinement frame destination bank scratch hw
  rw [ha.1,ha.2,hr.1,hr.2]
  exact ⟨rfl,rfl⟩

theorem refresh_static_fields {width : Nat} (frame : Frame width) (destination query : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (hw : 14<2^width) :
    let actual:=(refresh frame destination bank scratch).1
    WordHashControlFrames.slot actual query=WordHashControlFrames.slot frame query ∧
      WordHashControlFrames.capacity actual query=WordHashControlFrames.capacity frame query ∧
      WordHashControlFrames.metadata actual query=WordHashControlFrames.metadata frame query := by
  dsimp only
  rw [(refresh_refinement frame destination bank scratch hw).1]
  exact WordHashFrameCounters.static_fields frame destination query bank

end DynamicLexBFS.WordHashFrameReadProgram
