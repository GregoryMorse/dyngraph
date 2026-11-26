import WordHashInteriorControlCost
set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorCoreCost
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)

-- Resident frame IR charges are selected source-language charges. Physical
-- caller/context lowering and ownership remain separate obligations.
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
  let current:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  if current.tag.val=1 then
    let changed:=migratingRaw limit current heap scratch edit stack
    let installed:=WordHashInteriorCore.dualOutput current changed.2.state
    let retired:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode installed
    (changed.1,⟨retired,changed.2.state.memory,changed.2.accepted⟩)
  else match edit with
    | .put key value =>
      let placed:=WordHashInteriorControlCost.putRaw limit current false (WordHashABIResidentCore.single current heap) scratch key value stack
      match WordHashInteriorControl.value (WordHashInteriorControlCost.observation placed) with
      | none =>
        let bank:=WordHashWordInsert.result (WordHashInteriorControlCost.observation placed).1
        (placed,⟨WordHashInteriorCore.singleOutput current bank,bank.memory,false⟩)
      | some bank => (placed,⟨WordHashInteriorCore.singleOutput current bank,bank.memory,true⟩)
    | .erase key =>
      let removed:=WordHashInteriorControlCost.eraseRaw limit current false (WordHashABIResidentCore.single current heap) scratch key stack
      (removed.1,⟨WordHashInteriorCore.singleOutput current removed.2,removed.2.memory,true⟩)

def executeProfile {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) : (StackState width × WordHashErasedResidentCore.Outcome width) × Nat :=
  let normalized:=WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  let current:=normalized.1
  let overhead:=normalized.2+4
  if current.tag.val=1 then
    let changed:=migratingProfile limit current heap scratch edit stack
    let installed:=WordHashABIResidentCore.dualOutput current changed.1.2.state
    let retired:=WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode installed.1
    ((changed.1.1,⟨retired.1,changed.1.2.state.memory,changed.1.2.accepted⟩),overhead+24+changed.2+installed.2+retired.2+8)
  else match edit with
    | .put key value =>
      let placed:=WordHashInteriorControlCost.putProfile limit current false (WordHashABIResidentCore.single current heap) scratch key value stack
      let work:=overhead+30+placed.2+4+4+8
      match WordHashInteriorControl.value (WordHashInteriorControlCost.observation placed.1) with
      | none =>
        let bank:=WordHashWordInsert.result (WordHashInteriorControlCost.observation placed.1).1
        let installed:=WordHashABIResidentCore.singleOutput current bank
        ((placed.1,⟨installed.1,bank.memory,false⟩),work+installed.2)
      | some bank =>
        let installed:=WordHashABIResidentCore.singleOutput current bank
        ((placed.1,⟨installed.1,bank.memory,true⟩),work+installed.2)
    | .erase key =>
      let removed:=WordHashInteriorControlCost.eraseProfile limit current false (WordHashABIResidentCore.single current heap) scratch key stack
      let installed:=WordHashABIResidentCore.singleOutput current removed.1.2
      ((removed.1.1,⟨installed.1,removed.1.2.memory,true⟩),overhead+30+removed.2+4+8+installed.2)

theorem execute_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :
    executeRaw limit frame heap scratch edit stack=(executeProfile limit frame heap scratch edit stack).1 := by
  cases edit <;> simp only [executeRaw,executeProfile,←WordHashErasedResidentIR.run_erasure,
    ←migrating_erasure,←WordHashInteriorControlCost.put_erasure,←WordHashInteriorControlCost.erase_erasure,
    ←WordHashInteriorCore.single_output_erasure,←WordHashInteriorCore.dual_output_erasure]
  all_goals repeat' first | rfl | (split <;> try simp_all only [])

theorem execute_result {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (executeRaw limit frame heap scratch edit stack).2=WordHashInteriorCore.execute limit frame heap scratch edit := by
  cases edit <;> simp (disch:=assumption) only [executeRaw,WordHashInteriorCore.execute,migratingRaw,
    WordHashInteriorControlCost.scheduled_put_result,WordHashInteriorControlCost.scheduled_erase_result,
    WordHashInteriorControlCost.put_result,WordHashInteriorControlCost.erase_result]
  all_goals repeat' first | rfl | (split <;> try simp_all only [])

theorem execute_words {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :
    (executeRaw limit frame heap scratch edit stack).1.words=stack.words := by
  cases edit <;> simp only [executeRaw]
  all_goals split
  all_goals first
    | exact migrating_words limit _ heap scratch _ stack
    | (split <;> exact WordHashInteriorControlCost.put_words limit _ false _ scratch _ _ stack)
    | exact WordHashInteriorControlCost.erase_words limit _ false _ scratch _ stack

theorem execute_work {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (executeProfile limit frame heap scratch edit stack).2≤8192*(WordHashABIResidentCore.execute limit frame heap scratch edit).work := by
  let current:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  have hm:=migrating_work limit current heap scratch edit stack hw hb
  cases edit with
  | put key value =>
    have hp:=WordHashInteriorControlCost.put_work limit current false (WordHashABIResidentCore.single current heap) scratch key value stack
    simp only [migratingReference] at hm
    simp (disch:=assumption) only [executeProfile,WordHashABIResidentCore.execute,←WordHashErasedResidentIR.run_erasure,
      ←migrating_erasure,migrating_result,WordHashInteriorControl.projection,migratingReference,
      ←WordHashInteriorControlCost.put_erasure,WordHashInteriorControlCost.put_result,
      WordHashInteriorControl.put_erasure,WordHashInteriorControl.value_projection]
    split
    · simp only [current] at hm
      try dsimp only
      omega
    · simp only [current] at hp
      split <;> simp_all only [] <;> (try dsimp only) <;> omega
  | erase key =>
    have he:=WordHashInteriorControlCost.erase_work limit current false (WordHashABIResidentCore.single current heap) scratch key stack
    simp only [migratingReference] at hm
    simp (disch:=assumption) only [executeProfile,WordHashABIResidentCore.execute,←WordHashErasedResidentIR.run_erasure,
      ←migrating_erasure,migrating_result,WordHashInteriorControl.projection,migratingReference,
      ←WordHashInteriorControlCost.erase_erasure,WordHashInteriorControlCost.erase_result,WordHashInteriorControl.erase_erasure]
    split
    · simp only [current] at hm
      try dsimp only
      omega
    · simp only [current] at he
      try dsimp only
      omega

end DynamicLexBFS.WordHashInteriorCoreCost
