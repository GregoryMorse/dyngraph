module
public import PaperChildIndex

@[expose] public section

/-! Closed node/edge/reparent edits over actual indexed circular lists.
No ghost row is scanned. Level/parent/presence map writes are requests. -/
namespace DynamicLexBFS.PaperTreeEdits
open PaperVerifierMeter OwnedChildOwners
variable {α : Type} [DecidableEq α]

def rootEdge (r : α) (state : CircularTree.State α) (v : α) : Result Bool :=
  let out := PaperChildIndex.readIndex state.roots.index r v
  ⟨out.value.isSome,out.words+64,out.requests⟩

omit [DecidableEq α] in
theorem rootEdge_refines (r : α) (state : CircularTree.State α) (v : α) :
    (rootEdge r state v).value=CircularTree.rootEdge r state v ∧ units (rootEdge r state v) ≤ 256 := by
  have h := PaperChildIndex.readIndex_refines state.roots.index r v
  refine ⟨by simp only [rootEdge,h.1,CircularTree.rootEdge],?_⟩
  simp only [rootEdge,units]; simp only [units] at h; omega

def parent (r : α) (state : CircularTree.State α) (v : α) : Result (Option α) :=
  match state.parent v with
  | none => ⟨none,64,1⟩
  | some p => if p=r then
      let edge := rootEdge r state v
      ⟨if edge.value then some r else none,edge.words+64,edge.requests+1⟩
    else ⟨some p,64,1⟩

theorem parent_refines (r : α) (state : CircularTree.State α) (v : α) :
    (parent r state v).value=CircularTree.parent r state v ∧ units (parent r state v) ≤ 512 := by
  cases hp : state.parent v with
  | none => exact ⟨by simp only [parent,CircularTree.parent,hp],by simp only [parent,hp,units]; omega⟩
  | some p =>
    by_cases he : p=r
    · have h := rootEdge_refines r state v
      refine ⟨by simp only [parent,CircularTree.parent,hp,ite_eq_left he,h.1],?_⟩
      simp only [parent,hp,ite_eq_left he,units]; simp only [units] at h; omega
    · exact ⟨by simp only [parent,CircularTree.parent,hp,ite_eq_right he],
        by simp only [parent,hp,ite_eq_right he,units]; omega⟩

theorem parent_requests (r : α) (state : CircularTree.State α) (v : α) :
    (parent r state v).requests ≤ 3 := by
  cases hp : state.parent v with
  | none => simp only [parent,hp]; omega
  | some p =>
    by_cases he : p=r
    · simp only [parent,hp,ite_eq_left he,rootEdge,PaperChildIndex.readIndex]; omega
    · simp only [parent,hp,ite_eq_right he]; omega

def readLevel (tree : CircularTree.State α) (v : α) : Result Nat := ⟨(tree.level v).getD 0,64,1⟩

theorem level_view (r : α) (base : RankCore.State α) (tree : CircularTree.State α) (v : α) :
    (readLevel tree v).value=LevelValues.level (CircularCore.project r ⟨base,tree⟩) v ∧
    (readLevel tree v).words=64 ∧ (readLevel tree v).requests=1 := ⟨rfl,rfl,rfl⟩

def setLevel (state : CircularTree.State α) (v : α) (n : Nat) : Result (CircularTree.State α) :=
  ⟨{state with level := fun w => if w=v then some n else state.level w},64,1⟩

theorem level_refines (state : CircularTree.State α) (v : α) (n : Nat) :
    (setLevel state v n).value=(CircularTreeLevels.setLevel state v n).1 ∧ units (setLevel state v n) ≤ 128 :=
  ⟨rfl,by change 65 ≤ 128; decide⟩

def removeEdge (r : α) (state : CircularTree.State α) (p v : α) : Result (CircularTree.State α) :=
  if p=r then
    let cut := PaperChildIndex.erase state.roots r v
    ⟨{state with roots := cut.value},cut.words+64,cut.requests⟩
  else
    let moved := PaperChildIndex.appendErase state.children p r v
    ⟨{state with parent := writeParent state.parent v (some r),children := moved.value},
      moved.words+64,moved.requests+1⟩

theorem remove_refines (r : α) (state : CircularTree.State α) (p v : α) :
    (removeEdge r state p v).value=(CircularTreeEdges.removeEdge r state p v).1 ∧
    units (removeEdge r state p v) ≤ 8192 := by
  by_cases he : p=r
  · have h := PaperChildIndex.erase_refines state.roots r v
    refine ⟨by simp only [removeEdge,CircularTreeEdges.removeEdge,ite_eq_left he,h.1],?_⟩
    simp only [removeEdge,ite_eq_left he,units]; simp only [units] at h; omega
  · have h := PaperChildIndex.appendErase_refines state.children p r v
    refine ⟨by simp only [removeEdge,CircularTreeEdges.removeEdge,ite_eq_right he,h.1],?_⟩
    simp only [removeEdge,ite_eq_right he,units]; simp only [units] at h; omega

def addEdge (r : α) (state : CircularTree.State α) (p v : α) : Result (CircularTree.State α) :=
  if p=r then
    let added := PaperChildIndex.append state.roots r v
    ⟨{state with roots := added.value},added.words+64,added.requests⟩
  else
    let moved := PaperChildIndex.eraseAppend state.children r p v
    ⟨{state with parent := writeParent state.parent v (some p),children := moved.value},
      moved.words+64,moved.requests+1⟩

theorem add_refines (r : α) (state : CircularTree.State α) (p v : α) :
    (addEdge r state p v).value=(CircularTreeEdges.addEdge r state p v).1 ∧ units (addEdge r state p v) ≤ 8192 := by
  by_cases he : p=r
  · have h := PaperChildIndex.append_refines state.roots r v
    refine ⟨by simp only [addEdge,CircularTreeEdges.addEdge,ite_eq_left he,h.1],?_⟩
    simp only [addEdge,ite_eq_left he,units]; simp only [units] at h; omega
  · have h := PaperChildIndex.eraseAppend_refines state.children r p v
    refine ⟨by simp only [addEdge,CircularTreeEdges.addEdge,ite_eq_right he,h.1],?_⟩
    simp only [addEdge,ite_eq_right he,units]; simp only [units] at h; omega

def addNode (r : α) (state : CircularTree.State α) (v : α) : Result (CircularTree.State α) :=
  let prepared := PaperChildIndex.initOwner state.children v
  let added := PaperChildIndex.append prepared.value r v
  ⟨{state with
      parent := writeParent state.parent v (some r)
      level := fun w => if w=v then some ((state.level r).getD 0+1) else state.level w
      present := VirtualTree.writeFlag state.present v true
      children := added.value},
    prepared.words+added.words+128,prepared.requests+added.requests+4⟩

theorem addNode_refines (r : α) (state : CircularTree.State α) (v : α) :
    (addNode r state v).value=(CircularTreeNodes.addNode r state v).1 ∧ units (addNode r state v) ≤ 8192 := by
  have hp := PaperChildIndex.init_refines state.children v
  have ha := PaperChildIndex.append_refines (CircularIndexInit.initOwner state.children v).1 r v
  refine ⟨by simp only [addNode,hp.1,ha.1,CircularTreeNodes.addNode],?_⟩
  simp only [addNode,hp.1,units]; simp only [units] at hp ha; omega

def removeNode (r : α) (state : CircularTree.State α) (v : α) : Result (CircularTree.State α) :=
  let cut := PaperChildIndex.erase state.children r v
  ⟨{state with
      parent := writeParent state.parent v none
      level := fun w => if w=v then none else state.level w
      present := VirtualTree.writeFlag state.present v false
      children := cut.value},cut.words+128,cut.requests+3⟩

theorem removeNode_refines (r : α) (state : CircularTree.State α) (v : α) :
    (removeNode r state v).value=(CircularTreeNodes.removeNode r state v).1 ∧ units (removeNode r state v) ≤ 8192 := by
  have h := PaperChildIndex.erase_refines state.children r v
  refine ⟨by simp only [removeNode,h.1,CircularTreeNodes.removeNode],?_⟩
  simp only [removeNode,units]; simp only [units] at h; omega

def prepare (r : α) (state : CircularTree.State α) (v : α) : Result (CircularTree.State α) :=
  match state.parent v with
  | none => let out := addNode r state v; ⟨out.value,out.words+64,out.requests+1⟩
  | some p =>
    let edge := rootEdge r state v
    if p≠r ∨ edge.value=true then
      let out := removeEdge r state p v
      ⟨out.value,out.words+edge.words+64,out.requests+edge.requests+1⟩
    else ⟨state,edge.words+64,edge.requests+1⟩

theorem prepare_refines (r : α) (state : CircularTree.State α) (v : α) :
    (prepare r state v).value=(CircularTreePrepare.prepare r state v).1 ∧ units (prepare r state v) ≤ 16384 := by
  cases hp : state.parent v with
  | none =>
    have h := addNode_refines r state v
    refine ⟨by simp only [prepare,hp,h.1,CircularTreePrepare.prepare],?_⟩
    simp only [prepare,hp,units]; simp only [units] at h; omega
  | some p =>
    have he := rootEdge_refines r state v
    have hr := remove_refines r state p v
    by_cases hb : p≠r ∨ CircularTree.rootEdge r state v=true
    · refine ⟨by simp only [prepare,hp,he.1,ite_eq_left hb,hr.1,CircularTreePrepare.prepare],?_⟩
      simp only [prepare,hp,he.1,ite_eq_left hb,units]; simp only [units] at he hr; omega
    · refine ⟨by simp only [prepare,hp,he.1,ite_eq_right hb,CircularTreePrepare.prepare],?_⟩
      simp only [prepare,hp,he.1,ite_eq_right hb,units]; simp only [units] at he; omega

def reparent (r : α) (state : CircularTree.State α) (p v : α) : Result (CircularTree.State α) :=
  let prepared := prepare r state v
  let attached := addEdge r prepared.value p v
  let leveled := setLevel attached.value v ((attached.value.level p).getD 0+1)
  ⟨leveled.value,prepared.words+attached.words+leveled.words+64,
    prepared.requests+attached.requests+leveled.requests+1⟩

theorem reparent_refines (r : α) (state : CircularTree.State α) (p v : α) :
    (reparent r state p v).value=(CircularTreeReparent.reparent r state p v).1 ∧ units (reparent r state p v) ≤ 32768 := by
  have hp := prepare_refines r state v
  have ha := add_refines r (CircularTreePrepare.prepare r state v).1 p v
  have hl := level_refines (CircularTreeEdges.addEdge r (CircularTreePrepare.prepare r state v).1 p v).1 v
    (((CircularTreeEdges.addEdge r (CircularTreePrepare.prepare r state v).1 p v).1.level p).getD 0+1)
  refine ⟨by simp only [reparent,hp.1,ha.1,hl.1,CircularTreeReparent.reparent],?_⟩
  simp only [reparent,hp.1,ha.1,units]; simp only [units] at hp ha hl; omega

def assign (r : α) (state : CircularTree.State α) (p v : α) : Result (CircularTree.State α) :=
  if state.parent v=some p then
    let out := setLevel state v ((state.level p).getD 0+1)
    ⟨out.value,out.words+64,out.requests+2⟩
  else let out := reparent r state p v; ⟨out.value,out.words+64,out.requests+1⟩

theorem assign_refines (r : α) (state : CircularTree.State α) (p v : α) :
    (assign r state p v).value=(CircularTreeReparent.assign r state p v).1 ∧ units (assign r state p v) ≤ 65536 := by
  by_cases he : state.parent v=some p
  · have h := level_refines state v ((state.level p).getD 0+1)
    refine ⟨by simp only [assign,ite_eq_left he,h.1,CircularTreeReparent.assign],?_⟩
    simp only [assign,ite_eq_left he,units]; simp only [units] at h; omega
  · have h := reparent_refines r state p v
    refine ⟨by simp only [assign,ite_eq_right he,h.1,CircularTreeReparent.assign],?_⟩
    simp only [assign,ite_eq_right he,units]; simp only [units] at h; omega

def cleanup (r : α) (state : CircularTree.State α) (v : α) : Result (CircularTree.State α) :=
  let prepared := prepare r state v
  let removed := removeNode r prepared.value v
  ⟨removed.value,prepared.words+removed.words+64,prepared.requests+removed.requests⟩

theorem cleanup_refines (r : α) (state : CircularTree.State α) (v : α) :
    (cleanup r state v).value=(CircularCleanupStep.erase r state v).1 ∧ units (cleanup r state v) ≤ 32768 := by
  have hp := prepare_refines r state v
  have hr := removeNode_refines r (CircularTreePrepare.prepare r state v).1 v
  refine ⟨by simp only [cleanup,hp.1,hr.1,CircularCleanupStep.erase],?_⟩
  simp only [cleanup,hp.1,units]; simp only [units] at hp hr; omega

end DynamicLexBFS.PaperTreeEdits
