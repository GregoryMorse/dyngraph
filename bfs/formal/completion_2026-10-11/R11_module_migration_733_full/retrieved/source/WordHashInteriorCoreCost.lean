module
public import WordHashInteriorControlCost
public import WordHashInteriorFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorCoreCost
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)

-- Frame/context source moves and finite frame code now execute in the same
-- flat store. Physical RAM placement and ownership remain separate obligations.
def migratingRaw {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :=
  match edit with
  | .put key value => WordHashInteriorControlCost.scheduledPutRaw limit frame (WordHashABIResidentCore.dual frame heap) scratch key value stack
  | .erase key => WordHashInteriorControlCost.scheduledEraseRaw limit frame (WordHashABIResidentCore.dual frame heap) scratch key stack

def migratingProfile {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :=
  match edit with
  | .put key value => WordHashInteriorControlCost.scheduledPutProfile limit frame (WordHashABIResidentCore.dual frame heap) scratch key value stack
  | .erase key => WordHashInteriorControlCost.scheduledEraseProfile limit frame (WordHashABIResidentCore.dual frame heap) scratch key stack

def migratingReference {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) :=
  match edit with
  | .put key value => WordHashABIControl.scheduledPut (WordHashABIErase.program width) limit frame (WordHashABIResidentCore.dual frame heap) scratch key value
  | .erase key => WordHashABIControl.scheduledErase (WordHashABIErase.program width) limit frame (WordHashABIResidentCore.dual frame heap) scratch key

theorem migrating_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :
    migratingRaw limit frame heap scratch edit stack=(migratingProfile limit frame heap scratch edit stack).1 := by
  cases edit <;> simp only [migratingRaw,migratingProfile,←WordHashInteriorControlCost.scheduled_put_erasure,←WordHashInteriorControlCost.scheduled_erase_erasure]

theorem migrating_result {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (migratingRaw limit frame heap scratch edit stack).2=WordHashInteriorControl.projection (migratingReference limit frame heap scratch edit) := by
  cases edit <;> simp (disch:=assumption) only [migratingRaw,migratingReference,
    WordHashInteriorControlCost.scheduled_put_result,WordHashInteriorControlCost.scheduled_erase_result,
    WordHashInteriorControl.scheduled_put_erasure,WordHashInteriorControl.scheduled_erase_erasure]

theorem migrating_words {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :
    (migratingRaw limit frame heap scratch edit stack).1.words=stack.words := by
  cases edit <;> simp only [migratingRaw,WordHashInteriorControlCost.scheduled_put_words,WordHashInteriorControlCost.scheduled_erase_words]

theorem migrating_work {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (migratingProfile limit frame heap scratch edit stack).2≤8192*(migratingReference limit frame heap scratch edit).work := by
  cases edit with
  | put key value => exact WordHashInteriorControlCost.scheduled_put_work limit frame _ scratch key value stack hw hb
  | erase key => exact WordHashInteriorControlCost.scheduled_erase_work limit frame _ scratch key stack hw hb

def executeRaw {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) : StackState width × WordHashErasedResidentCore.Outcome width :=
  let normalized:=WordHashInteriorFrame.normalizeRaw frame stack
  let current:=normalized.2
  if current.tag.val=1 then
    let changed:=migratingRaw limit current heap scratch edit normalized.1
    let installed:=WordHashInteriorFrame.dualRaw current changed.2.state changed.1
    let retired:=WordHashInteriorFrame.normalizeRaw installed.2 installed.1
    (retired.1,⟨retired.2,changed.2.state.memory,changed.2.accepted⟩)
  else match edit with
    | .put key value =>
      let placed:=WordHashInteriorControlCost.putRaw limit current false (WordHashABIResidentCore.single current heap) scratch key value normalized.1
      match WordHashInteriorControl.value (WordHashInteriorControlCost.observation placed) with
      | none =>
        let bank:=WordHashWordInsert.result (WordHashInteriorControlCost.observation placed).1
        let installed:=WordHashInteriorFrame.singleRaw current bank placed
        (installed.1,⟨installed.2,bank.memory,false⟩)
      | some bank =>
        let installed:=WordHashInteriorFrame.singleRaw current bank placed
        (installed.1,⟨installed.2,bank.memory,true⟩)
    | .erase key =>
      let removed:=WordHashInteriorControlCost.eraseRaw limit current false (WordHashABIResidentCore.single current heap) scratch key normalized.1
      let installed:=WordHashInteriorFrame.singleRaw current removed.2 removed.1
      (installed.1,⟨installed.2,removed.2.memory,true⟩)

def executeProfile {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) : (StackState width × WordHashErasedResidentCore.Outcome width) × Nat :=
  let normalized:=WordHashInteriorFrame.normalizeProfile frame stack
  let current:=normalized.1.2
  let overhead:=normalized.2+4
  if current.tag.val=1 then
    let changed:=migratingProfile limit current heap scratch edit normalized.1.1
    let installed:=WordHashInteriorFrame.dualProfile current changed.1.2.state changed.1.1
    let retired:=WordHashInteriorFrame.normalizeProfile installed.1.2 installed.1.1
    ((retired.1.1,⟨retired.1.2,changed.1.2.state.memory,changed.1.2.accepted⟩),overhead+24+changed.2+installed.2+retired.2+8)
  else match edit with
    | .put key value =>
      let placed:=WordHashInteriorControlCost.putProfile limit current false (WordHashABIResidentCore.single current heap) scratch key value normalized.1.1
      let work:=overhead+30+placed.2+4+4+8
      match WordHashInteriorControl.value (WordHashInteriorControlCost.observation placed.1) with
      | none =>
        let bank:=WordHashWordInsert.result (WordHashInteriorControlCost.observation placed.1).1
        let installed:=WordHashInteriorFrame.singleProfile current bank placed.1
        ((installed.1.1,⟨installed.1.2,bank.memory,false⟩),work+installed.2)
      | some bank =>
        let installed:=WordHashInteriorFrame.singleProfile current bank placed.1
        ((installed.1.1,⟨installed.1.2,bank.memory,true⟩),work+installed.2)
    | .erase key =>
      let removed:=WordHashInteriorControlCost.eraseProfile limit current false (WordHashABIResidentCore.single current heap) scratch key normalized.1.1
      let installed:=WordHashInteriorFrame.singleProfile current removed.1.2 removed.1.1
      ((installed.1.1,⟨installed.1.2,removed.1.2.memory,true⟩),overhead+30+removed.2+4+8+installed.2)

theorem execute_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :
    executeRaw limit frame heap scratch edit stack=(executeProfile limit frame heap scratch edit stack).1 := by
  cases edit <;> simp only [executeRaw,executeProfile,←WordHashInteriorFrame.normalize_erasure,
    ←WordHashInteriorFrame.single_erasure,←WordHashInteriorFrame.dual_erasure,
    ←migrating_erasure,←WordHashInteriorControlCost.put_erasure,←WordHashInteriorControlCost.erase_erasure]
  all_goals repeat' first | rfl | (split <;> try simp_all only [])

theorem execute_result {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (executeRaw limit frame heap scratch edit stack).2=WordHashInteriorCore.execute limit frame heap scratch edit := by
  cases edit <;> simp (disch:=assumption) only [executeRaw,WordHashInteriorCore.execute,WordHashInteriorFrame.normalize_result,
    WordHashInteriorFrame.single_result,WordHashInteriorFrame.dual_result,migratingRaw,
    WordHashInteriorControlCost.scheduled_put_result,WordHashInteriorControlCost.scheduled_erase_result,
    WordHashInteriorControlCost.put_result,WordHashInteriorControlCost.erase_result]
  all_goals repeat' first | rfl | (split <;> try simp_all only [])

theorem execute_words {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :
    (executeRaw limit frame heap scratch edit stack).1.words=stack.words := by
  cases edit <;> simp only [executeRaw]
  all_goals split
  all_goals first
    | (rw [WordHashInteriorFrame.normalize_words,WordHashInteriorFrame.dual_words,migrating_words,WordHashInteriorFrame.normalize_words])
    | (split <;> rw [WordHashInteriorFrame.single_words,WordHashInteriorControlCost.put_words,WordHashInteriorFrame.normalize_words])
    | (rw [WordHashInteriorFrame.single_words,WordHashInteriorControlCost.erase_words,WordHashInteriorFrame.normalize_words])

theorem execute_work {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (executeProfile limit frame heap scratch edit stack).2≤8192*(WordHashABIResidentCore.execute limit frame heap scratch edit).work := by
  let current:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  let normalized:=(WordHashInteriorFrame.normalizeRaw frame stack).1
  have hm:=migrating_work limit current heap scratch edit normalized hw hb
  cases edit with
  | put key value =>
    have hp:=WordHashInteriorControlCost.put_work limit current false (WordHashABIResidentCore.single current heap) scratch key value normalized
    simp only [migratingReference] at hm
    simp (disch:=assumption) only [executeProfile,WordHashInteriorFrame.normalize_work,WordHashInteriorFrame.single_work,WordHashInteriorFrame.dual_work,
      ←WordHashInteriorFrame.normalize_erasure,←WordHashInteriorFrame.single_erasure,←WordHashInteriorFrame.dual_erasure,
      WordHashInteriorFrame.normalize_result,WordHashInteriorFrame.single_result,WordHashInteriorFrame.dual_result,
      WordHashInteriorCore.dual_output_erasure,WordHashABIResidentCore.execute,←WordHashErasedResidentIR.run_erasure,
      ←migrating_erasure,migrating_result,WordHashInteriorControl.projection,migratingReference,
      ←WordHashInteriorControlCost.put_erasure,WordHashInteriorControlCost.put_result,
      WordHashInteriorControl.put_erasure,WordHashInteriorControl.value_projection]
    split
    · simp only [current,normalized] at hm
      try dsimp only
      omega
    · simp only [current,normalized] at hp
      split <;> simp_all only [] <;> (try dsimp only) <;> omega
  | erase key =>
    have he:=WordHashInteriorControlCost.erase_work limit current false (WordHashABIResidentCore.single current heap) scratch key normalized
    simp only [migratingReference] at hm
    simp (disch:=assumption) only [executeProfile,WordHashInteriorFrame.normalize_work,WordHashInteriorFrame.single_work,WordHashInteriorFrame.dual_work,
      ←WordHashInteriorFrame.normalize_erasure,←WordHashInteriorFrame.single_erasure,←WordHashInteriorFrame.dual_erasure,
      WordHashInteriorFrame.normalize_result,WordHashInteriorFrame.single_result,WordHashInteriorFrame.dual_result,
      WordHashInteriorCore.dual_output_erasure,WordHashABIResidentCore.execute,←WordHashErasedResidentIR.run_erasure,
      ←migrating_erasure,migrating_result,WordHashInteriorControl.projection,migratingReference,
      ←WordHashInteriorControlCost.erase_erasure,WordHashInteriorControlCost.erase_result,WordHashInteriorControl.erase_erasure]
    split
    · simp only [current,normalized] at hm
      try dsimp only
      omega
    · simp only [current,normalized] at he
      try dsimp only
      omega

end DynamicLexBFS.WordHashInteriorCoreCost
