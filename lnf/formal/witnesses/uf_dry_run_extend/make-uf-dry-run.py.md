import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfDryRunExtend.lean')
p.write_text('''import LNF.Reducible.SourceUfRegistrationDfsProbe
import LNF.Reducible.SourceUfCallerRegistrationRestore
import LNF.Reducible.SourceLnfCollapseSets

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
    | some (.dictionary entries _) => return decide (entries rv |>.getD (.integer 0) = .integer 1)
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

''')
# Reuse existing payload transport proof verbatim with new, derived dictionary/array frames.
src=Path('lnf/formal/LNF/Reducible/SourceUfCallerRegistrationRestore.lean').read_text()
a=src.index('private theorem dictionaryLists_operations');b=src.index('theorem sourceUfCaller_registrationOperations_savedForest')
part=src[a:b].replace('dictionaryLists_operations','dictionaryLists_dryRun').replace('sourceUfOperations_payloadContents','sourceUfDryRunExtend_payloadContents')
part=part.replace('{before after : OwnedHeap}', '{before after : OwnedHeap} {layout : UfDryRunLayout} {head : Int} {seeds body : Nat} {result : UfDryRunOutcome}')
part=part.replace('SourceUfOperationsRun before after','SourceUfDryRunExtendRun layout head seeds before after result body')
import re
part=re.sub(r'sourceUfOperations_dictionaryFrame (\S+) run',r'(sourceUfDryRunExtend_dictionaryFrame \1 run).1',part)
part=re.sub(r'sourceUfOperations_arrayFrame (\S+) run',r'(sourceUfDryRunExtend_arrayFrame \1 run).1',part)
with p.open('a') as out:out.write(part)
# Whole prefix composition: ordinary original BEFORE inputs, actual prefix, actual dry-run.
src=Path('lnf/formal/LNF/Reducible/SourceUfRegistrationDfsProbe.lean').read_text()
a=src.index('theorem sourceUfCaller_registrationDfsProbeSavedMemory');b=src.index(' :\n    UfInsertionSavedMemory',a)
statement=src[a:b].replace('sourceUfCaller_registrationDfsProbeSavedMemory','sourceUfCaller_registrationDfsDryRun_savedInputs').replace('inserted after : OwnedHeap','inserted probed after : OwnedHeap')
statement=statement.replace('inserted after)', 'inserted probed)')
statement+='''
    {head : Int} {seeds body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryRunExtendRun ⟨self,targets.tree,targets.intervals⟩ head seeds probed after result body) :
    UfInsertionPayloadContents after.heap saved data ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have prefix := sourceUfCaller_registrationDfsProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
  exact ⟨sourceUfDryRunExtend_payloadContents prefix.2.2.1 dry,
    (sourceUfDryRunExtend_arrayFrame prefix.2.2.2.2.1 dry).1.trans prefix.2.2.2.2.1,
    (sourceUfDryRunExtend_arrayFrame prefix.2.2.2.2.2.1 dry).1.trans prefix.2.2.2.2.2.1,
    fun link member => (sourceUfDryRunExtend_arrayFrame (prefix.2.2.2.2.2.2.1 link member) dry).1.trans
      (prefix.2.2.2.2.2.2.1 link member)⟩

end LNF.Reducible.DfsD3
'''
with p.open('a') as out:out.write(statement)
