module

public import LNF.Reducible.SourceUfRegistrationDfsProbe
import LNF.Reducible.SourceUfCallerRegistrationRestore
import LNF.Reducible.SourceLnfCollapseSets

@[expose] public section

/-! Actual finite normal executions of prepared UF _dry_run_extend. The returned
    tag distinguishes OK, FOREIGN and ESCAPE; find may compress parent links.
    No union, unchanged AFTER heap, successful outcome, or protection certificate
    is assumed. Logical native sets allow arbitrary enumeration/pop order. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure UfDryRunLayout where
  self : Nat
  tree : Nat
  intervals : Nat

inductive UfDryRunOutcome where
  | ok | foreign | escape
  deriving DecidableEq

def sourceUfDrySkip (heap : Heap) (body : Nat) (head rv : Int) : Option Bool := do
  if rv = head then return true
  nativeIntSetContains heap (.reference body) rv

def sourceUfDryForeign (heap : Heap) (self : Nat) (rv : Int) : Option Bool := do
  let types ← readAttribute heap (.reference self) "looptype"
  match types with
  | .reference address =>
    match heap address with
    | some (.dictionary entries _) => return decide ((entries rv).getD (.integer 0) = .integer 1)
    | _ => none
  | _ => none

inductive SourceUfDryPredScanRun (layout : UfDryRunLayout) (work : Nat) (rv : Int) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceUfDryPredScanRun layout work rv [] state state
  | self {w : Int} {rest : List Int} {before after : OwnedHeap}
      (same : w = rv) (tail : SourceUfDryPredScanRun layout work rv rest before after) :
      SourceUfDryPredScanRun layout work rv (w :: rest) before after
  | back {w : Int} {rest : List Int} {before after : OwnedHeap}
      (different : w ≠ rv)
      (tree : readAttribute before.heap (.reference layout.self) "dfs_tree" = some (.reference layout.tree))
      (intervals : readAttribute before.heap (.reference layout.self) "dfs_int" = some (.reference layout.intervals))
      (guard : sourceCallerBackEdge before.heap layout.tree layout.intervals w rv = some true)
      (tail : SourceUfDryPredScanRun layout work rv rest before after) :
      SourceUfDryPredScanRun layout work rv (w :: rest) before after
  | add {w : Int} {rest : List Int} {before after : OwnedHeap} {added : Heap}
      (different : w ≠ rv)
      (tree : readAttribute before.heap (.reference layout.self) "dfs_tree" = some (.reference layout.tree))
      (intervals : readAttribute before.heap (.reference layout.self) "dfs_int" = some (.reference layout.intervals))
      (guard : sourceCallerBackEdge before.heap layout.tree layout.intervals w rv = some false)
      (call : SourceNativeGraphSetRun .add before.heap (.reference work) w added)
      (tail : SourceUfDryPredScanRun layout work rv rest ⟨added,before.owners⟩ after) :
      SourceUfDryPredScanRun layout work rv (w :: rest) before after

inductive SourceUfDryLoopRun (layout : UfDryRunLayout) (head : Int) (body work : Nat) :
    OwnedHeap → OwnedHeap → UfDryRunOutcome → Prop where
  | done {state : OwnedHeap} (empty : deletionSetLength state.heap work = some 0) :
      SourceUfDryLoopRun layout head body work state state .ok
  | skip {before popped found after : OwnedHeap} {size lp : Nat} {v rv : Int} {result : UfDryRunOutcome}
      (length : deletionSetLength before.heap work = some size) (positive : 0 < size)
      (pop : SourceLnfSetPopRun work before v popped)
      (lpRead : readAttribute popped.heap (.reference layout.self) "lp" = some (.reference lp))
      (find : SourceOfflineDsuFindRun lp v popped rv found)
      (guard : sourceUfDrySkip found.heap body head rv = some true)
      (tail : SourceUfDryLoopRun layout head body work found after result) :
      SourceUfDryLoopRun layout head body work before after result
  | foreign {before popped found : OwnedHeap} {size lp : Nat} {v rv : Int}
      (length : deletionSetLength before.heap work = some size) (positive : 0 < size)
      (pop : SourceLnfSetPopRun work before v popped)
      (lpRead : readAttribute popped.heap (.reference layout.self) "lp" = some (.reference lp))
      (find : SourceOfflineDsuFindRun lp v popped rv found)
      (guard : sourceUfDrySkip found.heap body head rv = some false)
      (foreign : sourceUfDryForeign found.heap layout.self rv = some true) :
      SourceUfDryLoopRun layout head body work before found .foreign
  | escape {before popped found : OwnedHeap} {size lp : Nat} {v rv : Int}
      (length : deletionSetLength before.heap work = some size) (positive : 0 < size)
      (pop : SourceLnfSetPopRun work before v popped)
      (lpRead : readAttribute popped.heap (.reference layout.self) "lp" = some (.reference lp))
      (find : SourceOfflineDsuFindRun lp v popped rv found)
      (guard : sourceUfDrySkip found.heap body head rv = some false)
      (foreign : sourceUfDryForeign found.heap layout.self rv = some false)
      (intervals : readAttribute found.heap (.reference layout.self) "dfs_int" = some (.reference layout.intervals))
      (ancestor : sourceCallerAncestor found.heap layout.intervals head rv = some false) :
      SourceUfDryLoopRun layout head body work before found .escape
  | advance {before popped found scanned after : OwnedHeap} {added : Heap} {size lp pred : Nat}
      {v rv : Int} {receiver : Value} {neighbors : List Int} {result : UfDryRunOutcome}
      (length : deletionSetLength before.heap work = some size) (positive : 0 < size)
      (pop : SourceLnfSetPopRun work before v popped)
      (lpRead : readAttribute popped.heap (.reference layout.self) "lp" = some (.reference lp))
      (find : SourceOfflineDsuFindRun lp v popped rv found)
      (guard : sourceUfDrySkip found.heap body head rv = some false)
      (foreign : sourceUfDryForeign found.heap layout.self rv = some false)
      (intervals : readAttribute found.heap (.reference layout.self) "dfs_int" = some (.reference layout.intervals))
      (ancestor : sourceCallerAncestor found.heap layout.intervals head rv = some true)
      (add : SourceNativeGraphSetRun .add found.heap (.reference body) rv added)
      (predRead : readAttribute added (.reference layout.self) "pred" = some (.reference pred))
      (rowRead : readSubscript added (.reference pred) (.integer rv) = some receiver)
      (enumerate : deletionSetInts added receiver = some neighbors)
      (scan : SourceUfDryPredScanRun layout work rv neighbors ⟨added,found.owners⟩ scanned)
      (tail : SourceUfDryLoopRun layout head body work scanned after result) :
      SourceUfDryLoopRun layout head body work before after result

inductive SourceUfDryRunExtendRun (layout : UfDryRunLayout) (head : Int) (seeds : Nat)
    (before : OwnedHeap) : OwnedHeap → UfDryRunOutcome → Nat → Prop where
  | run {body work : Nat} {allocated copied after : OwnedHeap} {result : UfDryRunOutcome}
      (bodySet : allocateOwned before body (.privateStorage 57) (.set []) = some allocated)
      (workSet : SourceLnfSetCopyRun seeds work allocated copied)
      (loop : SourceUfDryLoopRun layout head body work copied after result) :
      SourceUfDryRunExtendRun layout head seeds before after result body

-- Only effects reachable in the literal dry-run statements.
private inductive DryEffects : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : DryEffects state state
  | allocate {before middle after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
      (run : allocateOwned before address role object = some middle) (tail : DryEffects middle after) : DryEffects before after
  | set {before after : OwnedHeap} {middle : Heap} {method : NativeGraphSetMethod} {receiver : Value} {value : Int}
      (run : SourceNativeGraphSetRun method before.heap receiver value middle)
      (tail : DryEffects ⟨middle,before.owners⟩ after) : DryEffects before after
  | find {before middle after : OwnedHeap} {lp : Nat} {v rv : Int}
      (run : SourceOfflineDsuFindRun lp v before rv middle) (tail : DryEffects middle after) : DryEffects before after

private theorem effects_trans {a b c : OwnedHeap} (first : DryEffects a b) (second : DryEffects b c) : DryEffects a c := by
  induction first with
  | done => exact second
  | allocate run tail ih => exact .allocate run (ih second)
  | set run tail ih => exact .set run (ih second)
  | find run tail ih => exact .find run (ih second)

private theorem pop_effects {before after : OwnedHeap} {work : Nat} {v : Int}
    (run : SourceLnfSetPopRun work before v after) : DryEffects before after := by
  cases run with
  | pop remove => exact .set remove (.done _)

private theorem scan_effects {layout : UfDryRunLayout} {work : Nat} {rv : Int} {nodes : List Int} {before after : OwnedHeap}
    (run : SourceUfDryPredScanRun layout work rv nodes before after) : DryEffects before after := by
  induction run with
  | done => exact .done _
  | self same tail ih => exact ih
  | back different tree intervals guard tail ih => exact ih
  | add different tree intervals guard call tail ih => exact .set call ih

private theorem loop_effects {layout : UfDryRunLayout} {head : Int} {body work : Nat} {before after : OwnedHeap} {result : UfDryRunOutcome}
    (run : SourceUfDryLoopRun layout head body work before after result) : DryEffects before after := by
  induction run with
  | done => exact .done _
  | skip length positive pop lpRead find guard tail ih =>
    exact effects_trans (pop_effects pop) (.find find ih)
  | foreign length positive pop lpRead find guard foreign =>
    exact effects_trans (pop_effects pop) (.find find (.done _))
  | escape length positive pop lpRead find guard foreign intervals ancestor =>
    exact effects_trans (pop_effects pop) (.find find (.done _))
  | advance length positive pop lpRead find guard foreign intervals ancestor add predRead rowRead enumerate scan tail ih =>
    exact effects_trans (pop_effects pop) (.find find (.set add (effects_trans (scan_effects scan) ih)))

private theorem run_effects {layout : UfDryRunLayout} {head : Int} {seeds body : Nat} {before after : OwnedHeap} {result : UfDryRunOutcome}
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) : DryEffects before after := by
  cases run with
  | run bodySet workSet loop =>
    cases workSet with
    | copy read unique enumeration allocate => exact .allocate bodySet (.allocate allocate (loop_effects loop))

private theorem effects_dictionary {before after : OwnedHeap} {address : Nat} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order)) (run : DryEffects before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | allocate run tail ih =>
    have first := allocateOwned_existingObjects run _ _ typed
    exact (ih (first.trans typed)).trans first
  | set run tail ih =>
    have first := sourceNativeGraphSetRun_nonSetFrame run _ _ typed trivial
    exact (ih (first.trans typed)).trans first
  | find run tail ih =>
    have first := sourceUfDsuFind_dictionaryFrame typed run
    exact (ih (first.trans typed)).trans first

private theorem effects_array {before after : OwnedHeap} {address : Nat} {values : List Value}
    (typed : before.heap address = some (.array values)) (run : DryEffects before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | allocate run tail ih =>
    have first := allocateOwned_existingObjects run _ _ typed
    exact (ih (first.trans typed)).trans first
  | set run tail ih =>
    have first := sourceNativeGraphSetRun_nonSetFrame run _ _ typed trivial
    exact (ih (first.trans typed)).trans first
  | find run tail ih =>
    have first := sourceUfDsuFind_arrayFrame typed run
    exact (ih (first.trans typed)).trans first

private theorem compression_owners {before after : OwnedHeap} {root item : Nat}
    (run : SourceOfflineDsuCompressionRun root item before after) : after.owners = before.owners := by
  induction run with
  | done => rfl
  | next read guard assignmentRead write tail ih => exact ih.trans (ownedTreeAttributeAssign_owners write)

private theorem find_owners {before after : OwnedHeap} {lp : Nat} {v rv : Int}
    (run : SourceOfflineDsuFindRun lp v before rv after) : after.owners = before.owners := by
  cases run with
  | find lookup internal valueRead =>
    cases internal with
    | find walk compression => exact compression_owners compression

private theorem effects_owner {before after : OwnedHeap} {address : Nat} {object : Object}
    (typed : before.heap address = some object)
    (container : (∃ entries order, object = .dictionary entries order) ∨ ∃ values, object = .array values)
    (run : DryEffects before after) : after.owners address = before.owners address := by
  have heapFrame : ∀ {first last : OwnedHeap}, first.heap address = some object → DryEffects first last → last.heap address = first.heap address := by
    intro first last typed run
    rcases container with ⟨entries,order,rfl⟩ | ⟨values,rfl⟩
    · exact effects_dictionary typed run
    · exact effects_array typed run
  induction run with
  | done => rfl
  | @allocate before middle after cell role value run tail ih =>
    have frame := heapFrame typed (.allocate run (.done _))
    have separate : address ≠ cell := by
      intro same
      rw [same,allocateOwned_fresh run] at typed
      cases typed
    have owners := (allocateOwned_result run).2
    have first : middle.owners address = before.owners address := by simp [owners,separate]
    exact (ih (frame.trans typed)).trans first
  | set run tail ih =>
    have frame := heapFrame typed (.set run (.done _))
    exact ih (frame.trans typed)
  | find run tail ih =>
    have frame := heapFrame typed (.find run (.done _))
    exact (ih (frame.trans typed)).trans (congrFun (find_owners run) address)

theorem sourceUfDryRunExtend_dictionaryFrame {layout : UfDryRunLayout} {head : Int} {seeds body address : Nat}
    {before after : OwnedHeap} {result : UfDryRunOutcome} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address :=
  ⟨effects_dictionary typed (run_effects run),effects_owner typed (Or.inl ⟨entries,order,rfl⟩) (run_effects run)⟩

theorem sourceUfDryRunExtend_arrayFrame {layout : UfDryRunLayout} {head : Int} {seeds body address : Nat}
    {before after : OwnedHeap} {result : UfDryRunOutcome} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address :=
  ⟨effects_array typed (run_effects run),effects_owner typed (Or.inr ⟨values,rfl⟩) (run_effects run)⟩

private theorem dictionaryLists_dryRun {before after : OwnedHeap} {layout : UfDryRunLayout} {head : Int} {seeds body : Nat} {result : UfDryRunOutcome} {address : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists before.heap address data order)
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) : SnapshotDictionaryLists after.heap address data order := by
  apply snapshotDictionaryLists_ofRaw
    (((sourceUfDryRunExtend_dictionaryFrame view.typed run).1).trans view.typed) view.absent
  intro key value read
  obtain ⟨cell,values,reference,typed,actual⟩ := view.cells key value read
  exact ⟨cell,values,reference,((sourceUfDryRunExtend_arrayFrame typed run).1).trans typed,actual⟩

theorem sourceUfDryRunExtend_payloadContents {before after : OwnedHeap} {layout : UfDryRunLayout} {head : Int} {seeds body : Nat} {result : UfDryRunOutcome} {saved : UfInsertionSaved} {data : UfInsertionPayload}
    (contents : UfInsertionPayloadContents before.heap saved data)
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) : UfInsertionPayloadContents after.heap saved data := by
  have level : SnapshotLevelContents after.heap saved.dfs.level data.dfs.level := by
    cases typed : data.dfs.level with
    | none => simpa only [SnapshotLevelContents,typed] using contents.dfs.level
    | some value =>
      obtain ⟨address,reference,heap⟩ := (show ∃ address, saved.dfs.level = .reference address ∧
        before.heap address = some (.dictionary value.1 value.2) from by
          simpa only [SnapshotLevelContents,typed] using contents.dfs.level)
      exact ⟨address,reference,((sourceUfDryRunExtend_dictionaryFrame heap run).1).trans heap⟩
  exact ⟨⟨dictionaryLists_dryRun contents.dfs.children run,
      ((sourceUfDryRunExtend_dictionaryFrame contents.dfs.parents run).1).trans contents.dfs.parents,
      ((sourceUfDryRunExtend_arrayFrame contents.dfs.roots run).1).trans contents.dfs.roots,
      level,dictionaryLists_dryRun contents.dfs.intervals run,
      ((sourceUfDryRunExtend_dictionaryFrame contents.dfs.reverse run).1).trans contents.dfs.reverse⟩,
    ((sourceUfDryRunExtend_arrayFrame contents.dfsTuple run).1).trans contents.dfsTuple,
    ((sourceUfDryRunExtend_dictionaryFrame contents.children run).1).trans contents.children,
    ((sourceUfDryRunExtend_dictionaryFrame contents.intervals run).1).trans contents.intervals,
    ((sourceUfDryRunExtend_dictionaryFrame contents.forest run).1).trans contents.forest,
    ((sourceUfDryRunExtend_dictionaryFrame contents.parents run).1).trans contents.parents,
    ((sourceUfDryRunExtend_dictionaryFrame contents.types run).1).trans contents.types,
    ((sourceUfDryRunExtend_arrayFrame contents.counts run).1).trans contents.counts⟩

private theorem registry_dryRun {before after : OwnedHeap} {layout : UfDryRunLayout} {head : Int}
    {seeds body dictionary : Nat} {result : UfDryRunOutcome} {family : Int → StorageRole}
    (registry : ArrayCellRegistry before dictionary family)
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) : ArrayCellRegistry after dictionary family := by
  obtain ⟨entries,order,typed⟩ := registry.typed
  have dictionaryFrame := sourceUfDryRunExtend_dictionaryFrame typed run
  refine ⟨⟨entries,order,dictionaryFrame.1.trans typed⟩,?_⟩
  intro key value read
  have old : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa [readSubscript,dictionaryFrame.1] using read
  obtain ⟨cell,values,reference,owned,array⟩ := registry.cells key value old
  have frame := sourceUfDryRunExtend_arrayFrame array run
  exact ⟨cell,values,reference,frame.2.trans owned,frame.1.trans array⟩

theorem sourceUfDryRunExtend_savedInputs {before after : OwnedHeap} {layout : UfDryRunLayout} {head : Int}
    {seeds body : Nat} {result : UfDryRunOutcome} {saved : UfInsertionSaved} {data : UfInsertionPayload} {links : List UfSavedLink} {tupleValues : List Value}
    (memory : UfInsertionSavedMemory before saved) (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array (tupleValues)))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = before.heap saved.tuple ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have level : SnapshotLevelOwned after.owners saved.dfs.level := by
    cases typed : data.dfs.level with
    | none =>
      have same : saved.dfs.level = .none := by simpa only [SnapshotLevelContents,typed] using contents.dfs.level
      simp [SnapshotLevelOwned,same]
    | some value =>
      obtain ⟨address,reference,heap⟩ := (show ∃ address, saved.dfs.level = .reference address ∧
        before.heap address = some (.dictionary value.1 value.2) from by
          simpa only [SnapshotLevelContents,typed] using contents.dfs.level)
      have owned : before.owners address = some (.privateStorage 30) := by
        simpa only [SnapshotLevelOwned,reference] using memory.dfs.levelOwned
      simpa only [SnapshotLevelOwned,reference] using (sourceUfDryRunExtend_dictionaryFrame heap run).2.trans owned
  have native : UfInsertionSavedMemory after saved :=
    ⟨⟨(sourceUfDryRunExtend_dictionaryFrame contents.dfs.children.typed run).2.trans memory.dfs.childrenOwned,
      registry_dryRun memory.dfs.childCells run,
      (sourceUfDryRunExtend_dictionaryFrame contents.dfs.parents run).2.trans memory.dfs.parentsOwned,
      (sourceUfDryRunExtend_arrayFrame contents.dfs.roots run).2.trans memory.dfs.rootsOwned,level,
      (sourceUfDryRunExtend_dictionaryFrame contents.dfs.intervals.typed run).2.trans memory.dfs.intervalsOwned,
      registry_dryRun memory.dfs.intervalCells run,
      (sourceUfDryRunExtend_dictionaryFrame contents.dfs.reverse run).2.trans memory.dfs.reverseOwned⟩,
      (sourceUfDryRunExtend_dictionaryFrame contents.children run).2.trans memory.childRowsOwned,
      (sourceUfDryRunExtend_dictionaryFrame contents.intervals run).2.trans memory.intervalRowsOwned⟩
  have finalOuter : UfInsertionOuterSavedMemory after saved links :=
    ⟨(sourceUfDryRunExtend_dictionaryFrame contents.forest run).2.trans outer.forest,
      (sourceUfDryRunExtend_arrayFrame list run).2.trans outer.linksOwned,
      (fun link member => (sourceUfDryRunExtend_arrayFrame (rows link member) run).2.trans (outer.rows link member)),
      (sourceUfDryRunExtend_dictionaryFrame contents.parents run).2.trans outer.parents,
      (sourceUfDryRunExtend_dictionaryFrame contents.types run).2.trans outer.types,
      (sourceUfDryRunExtend_arrayFrame contents.counts run).2.trans outer.counts,
      (sourceUfDryRunExtend_arrayFrame tuple run).2.trans outer.tuple⟩
  exact ⟨native,finalOuter,sourceUfDryRunExtend_payloadContents contents run,
    (sourceUfDryRunExtend_arrayFrame contents.dfsTuple run).2.trans tupleOwner,
    (sourceUfDryRunExtend_arrayFrame tuple run).1,
    (sourceUfDryRunExtend_arrayFrame list run).1.trans list,
    fun link member => (sourceUfDryRunExtend_arrayFrame (rows link member) run).1.trans (rows link member)⟩

theorem sourceUfCaller_registrationDfsDryRun_savedInputs {before captured registered inserted probed after : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {head : Int} {seeds body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryRunExtendRun ⟨self,targets.tree,targets.intervals⟩ head seeds probed after result body) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have initialData := sourceUfCaller_registrationDfsProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
  have result := sourceUfDryRunExtend_savedInputs initialData.1 initialData.2.1 initialData.2.2.1
    initialData.2.2.2.1 initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2.1 dry
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,
    result.2.2.2.2.1.trans initialData.2.2.2.2.1,result.2.2.2.2.2⟩

end LNF.Reducible.DfsD3
