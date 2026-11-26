import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
header='''import LNF.Reducible.SourceCallerRegistrationClockShape

/-! Ordered interval stamp and reverse-node observations decoded from actual
native registration payloads on the same seeded heap. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem dfsRegistrationSnapshot_semanticClock {V : Type u}
    {data : DfsSnapshotPayload} {vertices : List Int} {label : Option V → Int}
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (shape : SnapshotClockShape data vertices) (virtualLabel : label none = 0)
    (scope : ∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) :
    ∃ pre post : Option V → Nat, ∃ reverse : Nat → Option (Option V),
      (∀ node, data.intervals (label node) = some [.integer (pre node),.integer (post node)]) ∧
      (∀ stamp : Nat, data.reverse stamp = encodedClockNode label (reverse stamp)) := by
  classical
  have coverage : ∀ node : Option V, label node = 0 ∨ label node ∈ vertices := by
    intro node
    cases node with
    | none => exact Or.inl virtualLabel
    | some node => exact Or.inr ((scope _).mpr ⟨node,rfl⟩)
  have intervals : ∀ node : Option V, ∃ low high : Nat,
      data.intervals (label node) = some [.integer low,.integer high] := by
    intro node
    have present := (invariant.intervalDomain (label node)).mpr (coverage node)
    cases read : data.intervals (label node) with
    | none => exact False.elim (present read)
    | some row =>
      obtain ⟨low,high,same⟩ := shape.1 _ _ read
      exact ⟨low,high,by rw [← same]; exact read⟩
  have reverse : ∀ stamp : Nat, ∃ node : Option (Option V),
      data.reverse stamp = encodedClockNode label node := by
    intro stamp
    cases read : data.reverse stamp with
    | none => exact ⟨none,read⟩
    | some value =>
      obtain ⟨key,domain,same⟩ := shape.2 _ _ read
      rcases domain with zero | registered
      · exact ⟨some none,by simpa [encodedClockNode,same,virtualLabel,zero] using read⟩
      · obtain ⟨node,labelled⟩ := (scope key).mp registered
        exact ⟨some (some node),by simpa [encodedClockNode,same,labelled] using read⟩
  refine ⟨(fun node => Classical.choose (intervals node)),
    (fun node => Classical.choose (Classical.choose_spec (intervals node))),
    (fun stamp => Classical.choose (reverse stamp)),?_,?_⟩
  · intro node
    exact Classical.choose_spec (Classical.choose_spec (intervals node))
  · intro stamp
    exact Classical.choose_spec (reverse stamp)

'''
base=(f/'SourceCallerSeedChildReads.lean').read_text().split('theorem sourceRedSeqStateRegistration_seedChildReads',1)[1].split('\n\nend',1)[0]
base='theorem sourceRedSeqStateRegistration_seedClockReads'+base
base=base.replace('∃ children : Option V → List (Option V),','∃ children : Option V → List (Option V),\n    ∃ pre post : Option V → Nat, ∃ reverse : Nat → Option (Option V),')
base=base.replace('      SnapshotChildValues data vertices ∧','      SnapshotChildValues data vertices ∧ SnapshotClockShape data vertices ∧\n      (∀ node, data.intervals (label node) = some [.integer (pre node),.integer (post node)]) ∧\n      (∀ stamp : Nat, data.reverse stamp = encodedClockNode label (reverse stamp)) ∧')
base=base.replace('consistent,unique,shape,values⟩ :=','consistent,unique,shape,values,clock⟩ :=')
base=base.replace('sourceRedSeqStateRegistration_childValues','sourceRedSeqStateRegistration_clockShape')
base=base.replace('  exact ⟨graph,successors,data,vertices,childCell,intervalCell,children,', '''  obtain ⟨pre,post,reverse,intervalRows,reverseRows⟩ := dfsRegistrationSnapshot_semanticClock invariant clock virtualLabel exactScope
  exact ⟨graph,successors,data,vertices,childCell,intervalCell,children,pre,post,reverse,''')
base=base.replace('parentReads,level,values,childRows','parentReads,level,values,clock,intervalRows,reverseRows,childRows')
Path('/tmp/SourceCallerSeedClockReads.lean').write_text(header+base+'\n\nend LNF.Reducible.DfsD3\n')
