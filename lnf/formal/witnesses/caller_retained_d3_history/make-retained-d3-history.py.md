import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
old=Path('lnf/formal/LNF/Reducible/SourceCallerRetainedMixedHistory.lean').read_text()
s='''import LNF.Reducible.SourceCallerAcceptedNonAdoptingSnapshot

/-! Fixed-vertex D3 caller histories including accepted non-adopting insertions.
The final native parent predicate classifies actual insertion results; native
snapshot and graph views are derived in chronological order, not assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

'''
a=old.index('inductive SourceRetainedMixedCalls');b=old.index('theorem sourceRedSeqDeletionRun_retainedNonTree_snapshotGraphReads')
s+=old[a:b].replace('SourceRetainedMixedCalls','SourceRetainedD3Calls')
s+='''  | accept {before middle after : OwnedHeap} {edges final : List (V × V)}
      {source target : V} {capture : SourceLnfClosureCapture}
      (head : SourceRedSeqInsertionRun caller capture (label (some source)) (label (some target))
        before middle (.returned true))
      (nonAdoption : sourceTreeParentRead middle.heap (.reference caller.dfs.tree)
        (.integer (label (some target))) ≠ some (.integer (label (some source))))
      (tail : SourceRetainedD3Calls label caller root parent ((source,target)::edges) middle final after) :
      SourceRetainedD3Calls label caller root parent edges before final after

'''
a=old.index('theorem sourceRetainedMixedCalls_snapshotGraphReads')
s+=old[a:].replace('sourceRetainedMixedCalls','sourceRetainedD3Calls').replace('SourceRetainedMixedCalls','SourceRetainedD3Calls')
case='''  | @accept before middle after edges final source target capture head nonAdoption tail ih =>
    have sourcePresent : readSubscript before.heap (.reference caller.successors)
        (.integer (graph.label (some source))) ≠ none := by
      have present := reads.cellRead (some source) (by simp)
      simpa only [address,present,ne_eq,reduceCtorEq,not_false_eq_true] using
        (show readSubscript before.heap (.reference graph.dictionary) (.integer (graph.label (some source))) ≠ none from by rw [present]; simp)
    have targetPresent : readSubscript before.heap (.reference caller.successors)
        (.integer (graph.label (some target))) ≠ none := by
      have present := reads.cellRead (some target) (by simp)
      rw [← address,present]; simp
    have currentSnapshot := sourceRedSeqInsertionRun_acceptedNonAdopting_snapshotReads memory sourcePresent targetPresent snapshotReads head nonAdoption
    have currentMemory := sourceRedSeqInsertionRun_memory memory head
    have currentDomain := sourceRedSeqInsertionRun_graphDomain memory different domain head
    have frame := sourceRedSeqInsertionRun_attributeFrame memory head
    have currentField : readAttribute middle.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
      simpa only [readAttribute,frame] using field
    have semantic : ∃ current : Option V → List (Option V), GraphInputReads middle.heap graph none current ∧
        ∀ a b : V, some b ∈ current (some a) ↔ (a = source ∧ b = target) ∨ some b ∈ successors (some a) := by
      cases head with
      | accepted register insert savedReads probe applyOperands apply =>
        have same := sourceCallerInsertionRegisterLoop_existingKeys memory
          (by intro node member; simp only [List.mem_cons,List.not_mem_nil,or_false] at member
              rcases member with rfl | rfl
              · exact sourcePresent
              · exact targetPresent) register
        subst_vars
        obtain ⟨current,currentReads,members⟩ := sourceCallerEdgeRun_semanticGraphInputReads memory domain address reads insert
        have inserted := sourceJointCallerMemory_edge memory insert
        have probed := sourceRedSeqInsertionProbeRun_result inserted savedReads probe
        have applied := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
        have graphFrame := graphPayloadFrame_trans probed.2.2.2.1 (sourceLnfOutsideFrame_graphPayload applied.2.2)
        exact ⟨current,graphFrame_graphInputReads inserted address currentReads graphFrame,members⟩
    obtain ⟨current,currentReads,members⟩ := semantic
    have currentMatching : ∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ (source,target)::edges := by
      intro a b
      rw [members,matching,List.mem_cons]
      constructor
      · rintro (⟨rfl,rfl⟩ | edge)
        · exact Or.inl rfl
        · exact Or.inr edge
      · rintro (equal | edge)
        · exact Or.inl ⟨congrArg Prod.fst equal,congrArg Prod.snd equal⟩
        · exact Or.inr edge
    have result := ih currentMemory currentDomain currentReads currentField currentSnapshot currentMatching
    exact ⟨result.1,result.2.1,result.2.2.1.trans frame,result.2.2.2⟩
'''
pos=s.index('  | @delete before middle after edges')
s=s[:pos]+case+s[pos:]
Path('lnf/formal/LNF/Reducible/SourceCallerRetainedD3History.lean').write_text(s)
