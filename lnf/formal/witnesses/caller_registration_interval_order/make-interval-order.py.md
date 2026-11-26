import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
old=(p/'SourceCallerRegistrationClockShape.lean').read_text()
pure='''
def SnapshotIntervalOrder (data : DfsSnapshotPayload) : Prop :=
  ∃ ending : Int, data.intervals 0 = some [.integer 1,.integer ending] ∧
    1 < ending ∧
    (∀ key low high : Int, key ≠ 0 →
      data.intervals key = some [.integer low,.integer high] →
      1 < low ∧ low < high ∧ high < ending) ∧
    (∀ a b alo ahi blo bhi : Int, a ≠ 0 → b ≠ 0 → a ≠ b →
      data.intervals a = some [.integer alo,.integer ahi] →
      data.intervals b = some [.integer blo,.integer bhi] →
      ahi < blo ∨ bhi < alo)

def SnapshotOrderedClockShape (data : DfsSnapshotPayload) (vertices : List Int) : Prop :=
  SnapshotClockShape data vertices ∧ SnapshotIntervalOrder data

theorem initialDfsSnapshot_intervalOrder : SnapshotIntervalOrder initialDfsSnapshotPayload := by
  refine ⟨2, rfl, by omega, ?_, ?_⟩
  · intro key low high nonzero read
    simp [initialDfsSnapshotPayload, nonzero] at read
  · intro a b alo ahi blo bhi nonzero other different read next
    simp [initialDfsSnapshotPayload, nonzero] at read

theorem snapshotIntervalOrder_registered {data : DfsSnapshotPayload}
    {node ending : Int} {rootValues : List Value}
    (ordered : SnapshotIntervalOrder data)
    (rootData : data.intervals 0 = some [.integer 1,.integer ending])
    (nonzero : node ≠ 0) :
    SnapshotIntervalOrder (registeredDfsSnapshotPayload data node 0 1 ending rootValues) := by
  obtain ⟨oldEnd, oldRoot, endGt, bounds, disjoint⟩ := ordered
  have eqEnd : oldEnd = ending := by
    have same := Option.some.inj (oldRoot.symm.trans rootData)
    exact Value.integer.inj (List.cons.inj (List.cons.inj same).2).1
  subst oldEnd
  have row : ∀ key low high : Int, key ≠ 0 →
      (registeredDfsSnapshotPayload data node 0 1 ending rootValues).intervals key =
        some [.integer low,.integer high] →
      (key = node ∧ low = ending ∧ high = ending + 1) ∨
      (key ≠ node ∧ data.intervals key = some [.integer low,.integer high]) := by
    intro key low high nz read
    by_cases atNode : key = node
    · left
      have same : [Value.integer ending, .integer (ending + 1)] = [.integer low,.integer high] := by
        simpa [registeredDfsSnapshotPayload,snapshotListDataSet,nz,atNode,nonzero] using read
      exact ⟨atNode, (Value.integer.inj (List.cons.inj same).1).symm,
        (Value.integer.inj (List.cons.inj (List.cons.inj same).2).1).symm⟩
    · exact Or.inr ⟨atNode, by simpa [registeredDfsSnapshotPayload,snapshotListDataSet,nz,atNode] using read⟩
  refine ⟨ending + 2, ?_, by omega, ?_, ?_⟩
  · simp [registeredDfsSnapshotPayload,snapshotListDataSet]
  · intro key low high nz read
    rcases row key low high nz read with ⟨same,lo,hi⟩ | ⟨different,old⟩
    · omega
    · have previous := bounds key low high nz old
      omega
  · intro a b alo ahi blo bhi anz bnz different ar br
    rcases row a alo ahi anz ar with ⟨an,al,ah⟩ | ⟨an,ar⟩
    · rcases row b blo bhi bnz br with ⟨bn,bl,bh⟩ | ⟨bn,br⟩
      · exact False.elim (different (an.trans bn.symm))
      · have previous := bounds b blo bhi bnz br
        right
        omega
    · rcases row b blo bhi bnz br with ⟨bn,bl,bh⟩ | ⟨bn,br⟩
      · have previous := bounds a alo ahi anz ar
        left
        omega
      · exact disjoint a b alo ahi blo bhi anz bnz different ar br

theorem snapshotOrderedClockShape_registered {data : DfsSnapshotPayload} {vertices : List Int}
    {node ending : Int} {rootValues : List Value}
    (shape : SnapshotOrderedClockShape data vertices)
    (rootData : data.intervals 0 = some [.integer 1,.integer ending]) (nonzero : node ≠ 0) :
    SnapshotOrderedClockShape (registeredDfsSnapshotPayload data node 0 1 ending rootValues) (node :: vertices) :=
  ⟨snapshotClockShape_registered shape.1 rootData,
    snapshotIntervalOrder_registered shape.2 rootData nonzero⟩

theorem snapshotOrderedClockShape_congr {data other : DfsSnapshotPayload} {vertices : List Int}
    (shape : SnapshotOrderedClockShape data vertices)
    (intervals : other.intervals = data.intervals) (reverse : other.reverse = data.reverse) :
    SnapshotOrderedClockShape other vertices := by
  rcases shape with ⟨⟨rows,events⟩, ending,root,gt,bounds,disjoint⟩
  exact ⟨⟨by simpa only [intervals] using rows, by simpa only [reverse] using events⟩,
    ending, by simpa only [intervals] using root,gt,
    by simpa only [intervals] using bounds,by simpa only [intervals] using disjoint⟩
'''
body=old[old.index('theorem sourceCallerAddNodeDfs_registrationClockShape'):]
body=body.replace('SnapshotClockShape','SnapshotOrderedClockShape').replace('registrationClockShape','registrationIntervalOrder').replace('_clockShape','_registrationIntervalOrder')
body=body.replace('snapshotClockShape_registered (node := node) (rootValues := rootValues) clock intervalRoot','snapshotOrderedClockShape_registered (node := node) (rootValues := rootValues) clock intervalRoot nonzero')
start=body.index('  refine ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape,nextValues,?_,?_⟩')
end=body.index('\nprivate theorem',start)
body=body[:start]+'''  exact ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape,nextValues,
    snapshotOrderedClockShape_congr nextClock intervalSame reverseSame⟩
'''+body[end:]
body=body.replace('initialDfsSnapshot_registrationIntervalOrder','⟨initialDfsSnapshot_clockShape, initialDfsSnapshot_intervalOrder⟩')
(p/'SourceCallerRegistrationIntervalOrder.lean').write_text('import LNF.Reducible.SourceCallerRegistrationClockShape\n\n/-! Strict native registration intervals; derived from actual writes, with no AFTER certificate. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n'+pure+'\n'+body)
