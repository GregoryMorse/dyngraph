module
public import WordHashPreparedFrameCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedCoreCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalCore (Geometry Budget Outcome)

attribute [local irreducible] WordHashPreparedScheduleCost.putProfile WordHashPreparedScheduleCost.eraseProfile
  WordHashPreparedControlFrontCost.putProfile WordHashPreparedControlFrontCost.eraseProfile
  WordHashInteriorControlCost.putProfile WordHashInteriorControlCost.eraseProfile
  WordHashInteriorCoreCost.migratingProfile WordHashPreparedFrameCost.rawProfile
  WordHashInteriorFrame.normalizeProfile WordHashInteriorFrame.singleProfile WordHashInteriorFrame.dualProfile

def kernelFactor : Nat := WordHashPreparedScheduleCost.factor+WordHashPreparedControlFrontCost.factor
def bodyFactor : Nat := kernelFactor+(WordHashPreparedFrameCost.allowance+16)
def factor : Nat := bodyFactor+(WordHashPreparedFrameCost.allowance+16)

theorem kernel_factor_bounds : WordHashPreparedScheduleCost.factor≤kernelFactor ∧
    WordHashPreparedControlFrontCost.factor≤kernelFactor := by unfold kernelFactor;omega

def migratingProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (state : State width) :=
  match edit with
  | .put key value => WordHashPreparedScheduleCost.putProfile base limit frame scratch key value (WordHashPhysicalCore.control frame state)
  | .erase key => WordHashPreparedScheduleCost.eraseProfile base limit frame scratch key (WordHashPhysicalCore.control frame state)

theorem migrating_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (state : State width) :
    (migratingProfile base limit frame scratch edit state).1=WordHashPhysicalCore.migrating base limit frame scratch edit state := by
  cases edit <;> simp only [migratingProfile,WordHashPhysicalCore.migrating,WordHashPreparedScheduleCost.put_erasure,WordHashPreparedScheduleCost.erase_erasure]

theorem migrating_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) (active : frame.tag.val=1) :
    (migratingProfile base limit frame scratch edit physical).2≤WordHashPreparedScheduleCost.factor*
      (WordHashInteriorCoreCost.migratingProfile limit frame heap scratch edit stack).2 := by
  have hr:=WordHashPhysicalCore.control_refines base capacity frame heap stack physical h hm
  unfold migratingProfile WordHashInteriorCoreCost.migratingProfile
  cases edit with
  | put key value =>
    exact WordHashPreparedScheduleCost.put_reference_charge base capacity limit frame _ scratch key value stack _ hr
      (WordHashPhysicalCore.layout _ _ _ _ false geo) (WordHashPhysicalCore.layout _ _ _ _ true geo) hs.1
  | erase key =>
    exact WordHashPreparedScheduleCost.erase_reference_charge base capacity limit frame _ scratch key stack _ hr
      (WordHashPhysicalCore.layout _ _ _ _ false geo) (WordHashPhysicalCore.layout _ _ _ _ true geo) hs.1 (hs.2 active)

def finishDualProfile {width : Nat} (frame : Frame width) (changed : WordHashPhysicalControl.Outcome width) : Outcome width × Nat :=
  let installed:=WordHashPreparedFrameCost.dualProfile frame changed.state.oldHead changed.state.oldCount changed.state.newHead changed.state.newCount changed.state.core
  let retired:=WordHashPreparedFrameCost.normalizeProfile installed.1.frame installed.1.core
  (⟨retired.1.core,retired.1.frame,changed.accepted⟩,installed.2+retired.2+16)

def finishPutProfile {width : Nat} (frame : Frame width) (placed : State width) : Outcome width × Nat :=
  let installed:=WordHashPreparedFrameCost.singleProfile frame (WordHashPhysicalErase.headCount placed) (WordHashPhysicalErase.liveCount placed) placed
  (⟨installed.1.core,installed.1.frame,if (WordHashPhysicalControl.returnedPacket placed).answerTag.val=0 then false else true⟩,installed.2+32)

def finishEraseProfile {width : Nat} (frame : Frame width) (removed : WordHashPhysicalErase.Outcome width) : Outcome width × Nat :=
  let installed:=WordHashPreparedFrameCost.singleProfile frame removed.heads removed.lives removed.state
  (⟨installed.1.core,installed.1.frame,true⟩,installed.2+16)

theorem finish_dual_erasure {width : Nat} (frame : Frame width) (changed : WordHashPhysicalControl.Outcome width) :
    (finishDualProfile frame changed).1=WordHashPhysicalCore.finishDual frame changed := by
  simp only [finishDualProfile,WordHashPhysicalCore.finishDual,WordHashPreparedFrameCost.dual_erasure,WordHashPreparedFrameCost.normalize_erasure]
theorem finish_put_erasure {width : Nat} (frame : Frame width) (placed : State width) :
    (finishPutProfile frame placed).1=WordHashPhysicalCore.finishPut frame placed := by
  simp only [finishPutProfile,WordHashPhysicalCore.finishPut,WordHashPreparedFrameCost.single_erasure]
theorem finish_erase_erasure {width : Nat} (frame : Frame width) (removed : WordHashPhysicalErase.Outcome width) :
    (finishEraseProfile frame removed).1=WordHashPhysicalCore.finishErase frame removed := by
  simp only [finishEraseProfile,WordHashPhysicalCore.finishErase,WordHashPreparedFrameCost.single_erasure]

theorem finish_dual_work {width : Nat} (frame : Frame width) (changed : WordHashPhysicalControl.Outcome width) :
    (finishDualProfile frame changed).2≤WordHashPreparedFrameCost.allowance := by
  let installed:=WordHashPreparedFrameCost.dualProfile frame changed.state.oldHead changed.state.oldCount changed.state.newHead changed.state.newCount changed.state.core
  have hi:=WordHashPreparedFrameCost.dual_work frame changed.state.oldHead changed.state.oldCount changed.state.newHead changed.state.newCount changed.state.core
  have hn:=WordHashPreparedFrameCost.normalize_work installed.1.frame installed.1.core
  have hb:=WordHashPreparedFrameCost.allowance_bounds.2.2
  change installed.2+(WordHashPreparedFrameCost.normalizeProfile installed.1.frame installed.1.core).2+16≤_
  change installed.2≤_ at hi
  omega
theorem finish_put_work {width : Nat} (frame : Frame width) (placed : State width) :
    (finishPutProfile frame placed).2≤WordHashPreparedFrameCost.allowance := by
  have hi:=WordHashPreparedFrameCost.single_work frame (WordHashPhysicalErase.headCount placed) (WordHashPhysicalErase.liveCount placed) placed
  have hb:=WordHashPreparedFrameCost.allowance_bounds.2.1
  change (WordHashPreparedFrameCost.singleProfile frame (WordHashPhysicalErase.headCount placed) (WordHashPhysicalErase.liveCount placed) placed).2+32≤_
  omega
theorem finish_erase_work {width : Nat} (frame : Frame width) (removed : WordHashPhysicalErase.Outcome width) :
    (finishEraseProfile frame removed).2≤WordHashPreparedFrameCost.allowance := by
  have hi:=WordHashPreparedFrameCost.single_work frame removed.heads removed.lives removed.state
  have hb:=WordHashPreparedFrameCost.allowance_bounds.2.1
  change (WordHashPreparedFrameCost.singleProfile frame removed.heads removed.lives removed.state).2+16≤_
  omega

attribute [local irreducible] migratingProfile finishDualProfile finishPutProfile finishEraseProfile

def bodyProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) : Outcome width × Nat :=
  if frame.tag.val=1 then
    let changed:=migratingProfile base limit frame scratch edit physical
    let out:=finishDualProfile frame changed.1
    (out.1,changed.2+out.2+16)
  else match edit with
  | .put key value =>
    let placed:=WordHashPreparedControlFrontCost.putProfile base limit frame false frame.head frame.count scratch key value physical
    let out:=finishPutProfile frame placed.1
    (out.1,placed.2+out.2+16)
  | .erase key =>
    let removed:=WordHashPreparedControlFrontCost.eraseProfile base limit frame false frame.head frame.count scratch key physical
    let out:=finishEraseProfile frame removed.1
    (out.1,removed.2+out.2+16)

def bodyWork {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) : Nat :=
  if frame.tag.val=1 then (WordHashInteriorCoreCost.migratingProfile limit frame heap scratch edit stack).2+1 else
    match edit with
    | .put key value => (WordHashInteriorControlCost.putProfile limit frame false (WordHashABIResidentCore.single frame heap) scratch key value stack).2+1
    | .erase key => (WordHashInteriorControlCost.eraseProfile limit frame false (WordHashABIResidentCore.single frame heap) scratch key stack).2+1

theorem body_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) :
    (bodyProfile base limit frame scratch edit physical).1=WordHashPhysicalCore.body base limit frame scratch edit physical := by
  cases edit <;> simp only [bodyProfile,WordHashPhysicalCore.body,migrating_erasure,finish_dual_erasure,finish_put_erasure,finish_erase_erasure,
    WordHashPreparedControlFrontCost.put_erasure,WordHashPreparedControlFrontCost.erase_erasure]
  all_goals split <;> rfl

theorem body_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    (bodyProfile base limit frame scratch edit physical).2≤bodyFactor*bodyWork limit frame heap scratch edit stack := by
  unfold bodyProfile bodyWork
  by_cases ht : frame.tag.val=1
  · simp only [ht,ite_true]
    have hc:=Nat.le_trans (migrating_reference_charge base capacity limit frame heap scratch edit stack physical h hm geo hs ht)
      (Nat.mul_le_mul_right _ kernel_factor_bounds.1)
    have hf:=finish_dual_work frame (migratingProfile base limit frame scratch edit physical).1
    unfold bodyFactor
    apply WordHashPreparedEraseCallCost.absorb kernelFactor (WordHashPreparedFrameCost.allowance+16)
      (WordHashInteriorCoreCost.migratingProfile limit frame heap scratch edit stack).2
    · omega
    · omega
  · simp only [ht,ite_false]
    cases edit with
    | put key value =>
      dsimp only
      have hc:=Nat.le_trans (WordHashPreparedControlFrontCost.put_reference_charge base capacity limit frame false
        (WordHashABIResidentCore.single frame heap) scratch key value stack physical h hm (WordHashPhysicalCore.layout _ _ _ _ false geo))
        (Nat.mul_le_mul_right _ kernel_factor_bounds.2)
      change (WordHashPreparedControlFrontCost.putProfile base limit frame false frame.head frame.count scratch key value physical).2≤_ at hc
      have hf:=finish_put_work frame (WordHashPreparedControlFrontCost.putProfile base limit frame false frame.head frame.count scratch key value physical).1
      unfold bodyFactor
      apply WordHashPreparedEraseCallCost.absorb kernelFactor (WordHashPreparedFrameCost.allowance+16)
        (WordHashInteriorControlCost.putProfile limit frame false (WordHashABIResidentCore.single frame heap) scratch key value stack).2
      · omega
      · omega
    | erase key =>
      dsimp only
      have hc:=Nat.le_trans (WordHashPreparedControlFrontCost.erase_reference_charge base capacity limit frame false
        (WordHashABIResidentCore.single frame heap) scratch key stack physical h hm (WordHashPhysicalCore.layout _ _ _ _ false geo)
        (WordHashPhysicalControl.word_budget base capacity stack.words frame.count geo.fits hs.1))
        (Nat.mul_le_mul_right _ kernel_factor_bounds.2)
      change (WordHashPreparedControlFrontCost.eraseProfile base limit frame false frame.head frame.count scratch key physical).2≤_ at hc
      have hf:=finish_erase_work frame (WordHashPreparedControlFrontCost.eraseProfile base limit frame false frame.head frame.count scratch key physical).1
      unfold bodyFactor
      apply WordHashPreparedEraseCallCost.absorb kernelFactor (WordHashPreparedFrameCost.allowance+16)
        (WordHashInteriorControlCost.eraseProfile limit frame false (WordHashABIResidentCore.single frame heap) scratch key stack).2
      · omega
      · omega

theorem reference_tail {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :
    bodyWork limit (WordHashInteriorFrame.normalizeRaw frame stack).2 heap scratch edit (WordHashInteriorFrame.normalizeRaw frame stack).1+1≤
      (WordHashInteriorCoreCost.executeProfile limit frame heap scratch edit stack).2 := by
  cases edit with
  | put key value =>
    unfold bodyWork WordHashInteriorCoreCost.executeProfile
    simp only [←WordHashInteriorFrame.normalize_erasure]
    split
    · omega
    · split <;> omega
  | erase key =>
    unfold bodyWork WordHashInteriorCoreCost.executeProfile
    simp only [←WordHashInteriorFrame.normalize_erasure]
    split <;> omega

def executeProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) : Outcome width × Nat :=
  let normalized:=WordHashPreparedFrameCost.normalizeProfile frame physical
  let out:=bodyProfile base limit normalized.1.frame scratch edit normalized.1.core
  (out.1,normalized.2+out.2+16)

theorem execute_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) :
    (executeProfile base limit frame scratch edit physical).1=WordHashPhysicalCore.execute base limit frame scratch edit physical := by
  simp only [executeProfile,WordHashPhysicalCore.execute,WordHashPreparedFrameCost.normalize_erasure,body_erasure]

theorem execute_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    (executeProfile base limit frame scratch edit physical).2≤factor*(WordHashInteriorCoreCost.executeProfile limit frame heap scratch edit stack).2 := by
  have hn:=WordHashPhysicalFrame.normalize_refines base capacity frame stack physical h
  have hw : 0<width := by have hh:=geo.literals;cases width <;> simp_all
  have hf : (WordHashInteriorFrame.normalizeRaw frame stack).2=WordHashFlatNormalize.normalize frame :=
    hn.2.symm.trans (WordHashPhysicalFrame.normalize_frame frame physical hw)
  have gr : Geometry base capacity limit (WordHashInteriorFrame.normalizeRaw frame stack).2 := by
    rw [hf];exact WordHashPhysicalCore.normalized_geometry base capacity limit frame geo
  have bs : Budget capacity (WordHashInteriorFrame.normalizeRaw frame stack).1.words (WordHashInteriorFrame.normalizeRaw frame stack).2 := by
    rw [WordHashInteriorFrame.normalize_words,hf];exact WordHashPhysicalCore.normalized_budget capacity stack.words frame hs
  have hb:=body_reference_charge base capacity limit _ heap scratch edit _ _ hn.1
    (by intro a ha;rw [WordHashInteriorFrame.normalize_heap];exact hm a ha) gr bs
  have hi:=WordHashPreparedFrameCost.normalize_work frame physical
  have ha:=Nat.le_trans hi WordHashPreparedFrameCost.allowance_bounds.1
  have ht:=reference_tail limit frame heap scratch edit stack
  unfold factor
  apply WordHashPreparedEraseCallCost.absorb bodyFactor (WordHashPreparedFrameCost.allowance+16) _ _ _ (hr:=ht)
  unfold executeProfile
  simp only [WordHashPreparedFrameCost.normalize_erasure]
  rw [hn.2]
  omega

theorem execute_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    WordHashPhysicalCore.ResultRep base capacity (WordHashInteriorCoreCost.executeProfile limit frame heap scratch edit stack).1 (executeProfile base limit frame scratch edit physical).1 ∧
    (executeProfile base limit frame scratch edit physical).2≤factor*(WordHashInteriorCoreCost.executeProfile limit frame heap scratch edit stack).2 := by
  constructor
  · rw [←WordHashInteriorCoreCost.execute_erasure,execute_erasure]
    exact WordHashPhysicalCore.execute_refines base capacity limit frame heap scratch edit stack physical h hm geo hs
  · exact execute_reference_charge base capacity limit frame heap scratch edit stack physical h hm geo hs

theorem execute_word_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    (executeProfile base limit frame scratch edit physical).2≤(factor*8192)*(WordHashABIResidentCore.execute limit frame heap scratch edit).work := by
  have hp:=execute_reference_charge base capacity limit frame heap scratch edit stack physical h hm geo hs
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame false (WordHashPhysicalCore.layout _ _ _ _ false geo)
  have ht:=Nat.mul_le_mul_left factor (WordHashInteriorCoreCost.execute_work limit frame heap scratch edit stack geo.literals hw.2.2)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

end DynamicLexBFS.WordHashPreparedCoreCost
