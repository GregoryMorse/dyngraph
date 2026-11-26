import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
header='''import LNF.Reducible.SourceCallerRegistrationParentRoot

/-! Actual native parent values bind to the registered virtual-root star on the
same seed graph and row addresses. No seeded DFS-Jungle validity is asserted. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

def registrationSourceParent {V : Type u} : Option V → Option (Option V)
  | none => none
  | some _ => some none

theorem dfsRegistrationSnapshot_semanticParentReads {V : Type u}
    {heap : Heap} {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    {vertices : List Int} {label : Option V → Int}
    (reads : DfsSnapshotReads heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (shape : SnapshotParentRootShape data) (injective : Function.Injective label)
    (virtualLabel : label none = 0)
    (covered : ∀ node : V, label (some node) ∈ vertices) :
    ∃ address order, readAttribute heap (.reference tree) "pred" = some (.reference address) ∧
      heap address = some (.dictionary data.parents order) ∧
      (∀ node, readSubscript heap (.reference address) (.integer (label node)) =
        some (sourceNodeValue label (registrationSourceParent node))) ∧
      registrationSourceParent (none : Option V) = none ∧
      (∀ node : Option V, registrationSourceParent node = none → node = none) := by
  obtain ⟨address,field,typed⟩ := reads.parentsData
  refine ⟨address,data.parentOrder,field,typed,?_,rfl,?_⟩
  · intro node
    cases node with
    | none => simpa [readSubscript,typed,registrationSourceParent,sourceNodeValue,virtualLabel] using shape.1
    | some node =>
      have nonzero : label (some node) ≠ 0 := by
        intro zero
        have impossible : (some node : Option V) = none := injective (zero.trans virtualLabel.symm)
        cases impossible
      have present := (invariant.parentDomain (label (some node))).mpr (Or.inr (covered node))
      simpa [readSubscript,typed,registrationSourceParent,sourceNodeValue,virtualLabel] using
        shape.2 (label (some node)) nonzero present
  · intro node nilParent
    cases node with
    | none => rfl
    | some node => cases nilParent

theorem sourceCallerSeedEdges_attributeObject {V : Type u}
    {label : Option V → Int} {layout : SourceRedSeqStateLayout} {edges : List (V × V)}
    {before after : OwnedHeap} {entries : String → Option Value} {order : List String}
    (typed : before.heap layout.dfs.tree = some (.attributes entries order))
    (run : SourceCallerSeedEdges label layout edges before after) :
    after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  induction run with
  | done => rfl
  | add head tail ih =>
    have frame := sourceCallerEdgeRun_nonSetFrame head _ _ typed trivial
    exact (ih (frame.trans typed)).trans frame

theorem sourceRedSeqStateRegistration_levelTyped {V : Type u}
    {origin initialized registered after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {nodes : List Int} {root : Int} {label : Option V → Int} {edges : List (V × V)}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered after) :
    readAttribute after.heap (.reference layout.dfs.tree) "level" = none ∧
      LevelDictionaryTyped after.heap (.reference layout.dfs.tree) := by
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have registrationFrame := sourceCallerInsertionRegisterLoop_attributeFrame memory registration
  have registeredTyped := registrationFrame.trans typed
  have seedFrame := sourceCallerSeedEdges_attributeObject registeredTyped seed
  have absent : readAttribute after.heap (.reference layout.dfs.tree) "level" = none := by
    simp [readAttribute,seedFrame,registeredTyped,constructorAttributes,attributePut]
  refine ⟨absent,?_⟩
  intro receiver field
  rw [absent] at field
  cases field

'''
s=(p/'SourceCallerSeedSnapshotConsistency.lean').read_text()
s=s[s.index('theorem sourceRedSeqStateRegistration_seedSnapshotConsistency'):s.index('end LNF.Reducible.DfsD3')]
s=s.replace('sourceRedSeqStateRegistration_seedSnapshotConsistency','sourceRedSeqStateRegistration_seedParentRootReads')
s=s.replace('sourceRedSeqStateRegistration_snapshotConsistency','sourceRedSeqStateRegistration_parentRootReads')
s=s.replace('members,consistent,unique⟩','members,consistent,unique,shape⟩')
s=s.replace('      ∀ node, ∃ childValues intervalValues,','''      SnapshotParentRootShape data ∧
      (∃ address order, readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference address) ∧
        after.heap address = some (.dictionary data.parents order) ∧
        (∀ node, readSubscript after.heap (.reference address) (.integer (label node)) =
          some (sourceNodeValue label (registrationSourceParent node))) ∧
        registrationSourceParent (none : Option V) = none ∧
        (∀ node : Option V, registrationSourceParent node = none → node = none)) ∧
      LevelDictionaryTyped after.heap (.reference layout.dfs.tree) ∧
      ∀ node, ∃ childValues intervalValues,''')
s=s.replace('  exact ⟨graph,successors,data,vertices,childCell,intervalCell,', '''  have parentReads := dfsRegistrationSnapshot_semanticParentReads seededReads invariant shape injective virtualLabel
    (fun node => (exactScope _).mpr ⟨node,rfl⟩)
  have level := (sourceRedSeqStateRegistration_levelTyped live init registration seed).2
  exact ⟨graph,successors,data,vertices,childCell,intervalCell,''')
s=s.replace('exactScope,consistent,unique,rows⟩','exactScope,consistent,unique,shape,parentReads,level,rows⟩')
(p/'SourceCallerSeedParentRootReads.lean').write_text(header+s+'\nend LNF.Reducible.DfsD3\n')
