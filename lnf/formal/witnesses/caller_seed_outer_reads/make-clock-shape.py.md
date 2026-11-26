import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
header='''import LNF.Reducible.SourceCallerSeedChildReads

/-! Native interval/reverse shape from actual construction and registration.
No desired semantic clocks or AFTER payloads occur in the premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def SnapshotClockShape (data : DfsSnapshotPayload) (vertices : List Int) : Prop :=
  (∀ key row, data.intervals key = some row →
    ∃ low high : Nat, row = [.integer low,.integer high]) ∧
  (∀ stamp value, data.reverse stamp = some value →
    ∃ key, (key = 0 ∨ key ∈ vertices) ∧ value = .integer key)

theorem initialDfsSnapshot_clockShape : SnapshotClockShape initialDfsSnapshotPayload [] := by
  constructor
  · intro key row read
    by_cases zero : key = 0
    · exact ⟨1,2,by simpa [initialDfsSnapshotPayload,zero] using read.symm⟩
    · simp [initialDfsSnapshotPayload,zero] at read
  · intro stamp value read
    by_cases one : stamp = 1
    · exact ⟨0,Or.inl rfl,by simpa [initialDfsSnapshotPayload,one] using read.symm⟩
    · by_cases two : stamp = 2
      · exact ⟨0,Or.inl rfl,by simpa [initialDfsSnapshotPayload,one,two] using read.symm⟩
      · simp [initialDfsSnapshotPayload,one,two] at read

theorem snapshotClockShape_registered {data : DfsSnapshotPayload} {vertices : List Int}
    {node ending : Int} {rootValues : List Value}
    (shape : SnapshotClockShape data vertices)
    (rootData : data.intervals 0 = some [.integer 1,.integer ending]) :
    SnapshotClockShape (registeredDfsSnapshotPayload data node 0 1 ending rootValues) (node :: vertices) := by
  obtain ⟨low,high,same⟩ := shape.1 0 _ rootData
  have endEq : ending = (high : Int) := Value.integer.inj (List.cons.inj (List.cons.inj same).2).1
  constructor
  · intro key row read
    by_cases zero : key = 0
    · refine ⟨1,high + 2,?_⟩
      simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,endEq] using read.symm
    · by_cases atNode : key = node
      · have nonzero : node ≠ 0 := fun equal => zero (atNode.trans equal)
        refine ⟨high,high + 1,?_⟩
        simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,atNode,nonzero,endEq] using read.symm
      · exact shape.1 key row (by simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,atNode] using read)
  · intro stamp value read
    by_cases last : stamp = ending + 2
    · exact ⟨0,Or.inl rfl,by simpa [registeredDfsSnapshotPayload,last] using read.symm⟩
    · by_cases next : stamp = ending + 1
      · exact ⟨node,Or.inr (by simp),by simpa [registeredDfsSnapshotPayload,last,next] using read.symm⟩
      · by_cases old : stamp = ending
        · exact ⟨node,Or.inr (by simp),by simpa [registeredDfsSnapshotPayload,last,next,old] using read.symm⟩
        · obtain ⟨key,present,encoded⟩ := shape.2 stamp value
            (by simpa [registeredDfsSnapshotPayload,last,next,old] using read)
          exact ⟨key,present.elim Or.inl (fun member => Or.inr (by simp [member])),encoded⟩

theorem sourceCallerAddNodeDfs_registrationClockShape {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat}
    {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children) (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices) (clock : SnapshotClockShape data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∃ updated, DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧
      SnapshotChildValues updated (node :: vertices) ∧ SnapshotClockShape updated (node :: vertices) := by
  obtain ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape,nextValues⟩ :=
    sourceCallerAddNodeDfs_registrationChildValues storage reads invariant consistent unique shape values nonzero fresh rootRead run
  have absent : data.intervals node = none := by
    by_cases absent : data.intervals node = none
    · exact absent
    · exact False.elim (((invariant.intervalDomain node).mp absent).elim nonzero fresh)
  obtain ⟨rootValues,ending,childRoot,intervalRoot,reverseEnd,reverseAbove⟩ := invariant.frontier
  have result := sourceCallerAddNodeDfs_clockData storage rootRead reads.intervalData absent intervalRoot
    reads.reverseData reverseEnd (reverseAbove _ (by omega)) (reverseAbove _ (by omega)) run
  have intervalSame := snapshotDictionaryLists_data_unique nextReads.intervalData result.1
  have reverseSame := (Object.dictionary.inj (Option.some.inj (nextReads.reverseData.symm.trans result.2))).1
  have nextClock := snapshotClockShape_registered (node := node) (rootValues := rootValues) clock intervalRoot
  refine ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape,nextValues,?_,?_⟩
  · intro key row read
    exact nextClock.1 key row (by simpa only [registeredDfsSnapshotPayload,intervalSame] using read)
  · intro stamp value read
    exact nextClock.2 stamp value (by simpa only [registeredDfsSnapshotPayload,reverseSame] using read)

'''
base=(f/'SourceCallerRegistrationChildValues.lean').read_text().split('theorem sourceCallerInitDfsRootRun_childValues',1)[1].split('\n\n\n\nend',1)[0]
base='theorem sourceCallerInitDfsRootRun_clockShape'+base
base=base.replace('_childValues','_clockShape')
base=base.replace('SnapshotChildValues data [root] := by','SnapshotChildValues data [root] ∧ SnapshotClockShape data [root] := by')
base=base.replace('SnapshotChildValues updated (node :: vertices) := by','SnapshotChildValues updated (node :: vertices) ∧ SnapshotClockShape updated (node :: vertices) := by')
base=base.replace('SnapshotChildValues updated final := by','SnapshotChildValues updated final ∧ SnapshotClockShape updated final := by')
base=base.replace('SnapshotChildValues data vertices := by','SnapshotChildValues data vertices ∧ SnapshotClockShape data vertices := by')
base=base.replace('(values : SnapshotChildValues data vertices)','(values : SnapshotChildValues data vertices) (clock : SnapshotClockShape data vertices)')
base=base.replace('initialDfsSnapshot_clockShape nonzero','initialDfsSnapshot_childValues initialDfsSnapshot_clockShape nonzero') # replacement renames lemma unintentionally, now need both
base=base.replace('consistent unique shape values nonzero','consistent unique shape values clock nonzero')
base=base.replace('consistent unique shape values coverage','consistent unique shape values clock coverage')
base=base.replace('consistent, unique, shape, values⟩','consistent, unique, shape, values, clock⟩')
base=base.replace('nextShape, nextValues⟩','nextShape, nextValues, nextClock⟩')
base=base.replace('nextShape,nextValues⟩','nextShape,nextValues,nextClock⟩')
base=base.replace('shape,values⟩','shape,values,clock⟩')
base=base.replace('nextShape,nextValues⟩','nextShape,nextValues,nextClock⟩')
base=base.replace('consistent,unique,shape,values⟩','consistent,unique,shape,values,clock⟩')
base=base.replace('invariant consistent unique shape values coverage','invariant consistent unique shape values clock coverage')
# Core theorem has capital ClockShape, generated calls need exact name.
base=base.replace('sourceCallerAddNodeDfs_registrationChildValues','sourceCallerAddNodeDfs_registrationClockShape')
# Renaming all suffixes changed helper rootGraph_objects? unchanged. Preserve rootGraph duplicate private helper from previous imported module by removal.
start=base.find('private theorem rootGraph_objects')
if start>=0:
    end=base.find('theorem sourceRedSeqStateRun_clockShape',start)
    base=base[:start]+base[end:]
# Its former private helper is inaccessible: use a differently named local copy.
prior=(f/'SourceCallerRegistrationChildValues.lean').read_text()
start=prior.index('private theorem rootGraph_objects');end=prior.index('theorem sourceRedSeqStateRun_childValues',start)
helper=prior[start:end].replace('rootGraph_objects','clockRootGraph_objects')
base=base.replace('rootGraph_objects','clockRootGraph_objects')
(f/'SourceCallerRegistrationClockShape.lean').write_text(header+helper+base+'\n\nend LNF.Reducible.DfsD3\n')
