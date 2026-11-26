import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
header='''import LNF.Reducible.SourceCallerRegistrationChildValues

/-! Decode actual ordered registration rows on exact semantic labels. This
binds the live registration star, without asserting seeded DFS-Jungle validity. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem encodeNodes_of_valueRange {N : Type u} {label : N → Int} {values : List Value}
    (range : ∀ value, value ∈ values → ∃ node, value = .integer (label node)) :
    ∃ nodes, encodeNodes label nodes = values := by
  induction values with
  | nil => exact ⟨[],rfl⟩
  | cons value rest ih =>
    obtain ⟨node,same⟩ := range value (by simp)
    obtain ⟨nodes,encoded⟩ := ih (fun value member => range value (by simp [member]))
    exact ⟨node :: nodes,by simp [encodeNodes,encoded,same]⟩

theorem dfsRegistrationSnapshot_semanticChildren {V : Type u}
    {heap : Heap} {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    {vertices : List Int} {label : Option V → Int}
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (values : SnapshotChildValues data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children) (shape : SnapshotParentRootShape data)
    (injective : Function.Injective label) (virtualLabel : label none = 0)
    (scope : ∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) :
    ∃ children : Option V → List (Option V),
      (∀ node, data.children (label node) = some (encodeNodes label (children node))) ∧
      (∀ node, (encodeNodes label (children node)).Nodup) ∧
      (∀ source target, .integer (label target) ∈ encodeNodes label (children source) →
        registrationSourceParent target = some source) := by
  classical
  have coverage : ∀ node : Option V, label node = 0 ∨ label node ∈ vertices := by
    intro node
    cases node with
    | none => exact Or.inl virtualLabel
    | some node => exact Or.inr ((scope _).mpr ⟨node,rfl⟩)
  have decoded : ∀ node : Option V, ∃ row : List (Option V),
      data.children (label node) = some (encodeNodes label row) := by
    intro node
    have present := (invariant.childDomain (label node)).mpr (coverage node)
    cases read : data.children (label node) with
    | none => exact False.elim (present read)
    | some row =>
      have range : ∀ value, value ∈ row → ∃ target : Option V, value = .integer (label target) := by
        intro value member
        obtain ⟨key,registered,same⟩ := values _ row read value member
        obtain ⟨target,labelled⟩ := (scope key).mp registered
        exact ⟨some target,by simpa [labelled] using same⟩
      obtain ⟨nodes,encoded⟩ := encodeNodes_of_valueRange range
      exact ⟨nodes,by rw [encoded]; exact read⟩
  let children := fun node => Classical.choose (decoded node)
  have rows : ∀ node, data.children (label node) = some (encodeNodes label (children node)) :=
    fun node => Classical.choose_spec (decoded node)
  refine ⟨children,rows,?_,?_⟩
  · intro node
    exact unique _ _ (rows node)
  · intro source target member
    have parent := consistent _ _ (rows source) (label target) member
    cases target with
    | none =>
      have impossible := shape.1.symm.trans (by simpa [virtualLabel] using parent)
      cases impossible
    | some target =>
      have nonzero : label (some target) ≠ 0 := by
        intro zero
        have impossible : (some target : Option V) = none := injective (zero.trans virtualLabel.symm)
        cases impossible
      have present := (invariant.parentDomain _).mpr (Or.inr ((scope _).mpr ⟨target,rfl⟩))
      have equal := shape.2 _ nonzero present
      have zero := Value.integer.inj (Option.some.inj (parent.symm.trans equal))
      have sourceRoot : source = none := injective (zero.trans virtualLabel.symm)
      simp [registrationSourceParent,sourceRoot]

'''
# Remove unused universe variables; all explicit declarations must remain well scoped.
header=header.replace('    {heap : Heap} {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}\n','    {data : DfsSnapshotPayload}\n')
base=(f/'SourceCallerSeedParentRootReads.lean').read_text().split('theorem sourceRedSeqStateRegistration_seedParentRootReads',1)[1].split('\n\n\n\nend',1)[0]
base='theorem sourceRedSeqStateRegistration_seedChildReads'+base
base=base.replace('∃ childCell intervalCell : Option V → Nat,','∃ childCell intervalCell : Option V → Nat, ∃ children : Option V → List (Option V),')
base=base.replace('      LevelDictionaryTyped after.heap (.reference layout.dfs.tree) ∧','      LevelDictionaryTyped after.heap (.reference layout.dfs.tree) ∧\n      SnapshotChildValues data vertices ∧\n      (∀ node, data.children (label node) = some (encodeNodes label (children node))) ∧\n      (∀ node, (encodeNodes label (children node)).Nodup) ∧\n      (∀ source target, .integer (label target) ∈ encodeNodes label (children source) →\n        registrationSourceParent target = some source) ∧')
base=base.replace('consistent,unique,shape⟩ :=','consistent,unique,shape,values⟩ :=')
base=base.replace('sourceRedSeqStateRegistration_parentRootReads','sourceRedSeqStateRegistration_childValues')
base=base.replace('  exact ⟨graph,successors,data,vertices,childCell,intervalCell,', '''  obtain ⟨children,childRows,childUnique,childConsistent⟩ := dfsRegistrationSnapshot_semanticChildren
    invariant values consistent unique shape injective virtualLabel exactScope
  exact ⟨graph,successors,data,vertices,childCell,intervalCell,children,''')
base=base.replace('parentReads,level,rows⟩','parentReads,level,values,childRows,childUnique,childConsistent,rows⟩')
(f/'SourceCallerSeedChildReads.lean').write_text(header+base+'\n\nend LNF.Reducible.DfsD3\n')
