import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
old=Path('lnf/formal/LNF/Reducible/SourceCallerMixedOuterReads.lean').read_text()
a=old.index('theorem sourceRedSeqStateRegistration_mixedCalls_currentOuterMemory');b=old.index(' := by',a)
header=old[a:b].replace('_mixedCalls_','_d3Calls_').replace('SourceRetainedMixedCalls','SourceRetainedD3Calls')
clock=old[old.index('  obtain ⟨graph,successors,data,vertices'):old.index('  have different :=')]
s='''import LNF.Reducible.SourceCallerD3CurrentOuterReads

/-! Constructor/registration/seed binding for the general D3 history theorem.
Initial native reads, level absence and final caller operands are source-derived.
No AFTER read, SourceOuterMemory or valid seeded Configuration premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+header+' := by\n'+clock+'''  obtain ⟨layout,tree,clock,env,oldSuccessors,labelAddress,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    oldMemory,oldGraph,oldMatching,oldCall,oldReads,oldOuter⟩ :=
    sourceRedSeqStateRegistration_seedOuterMemory live init registration label injective virtualLabel rootLabel
      covered scope seed source target window stack visited startupTime windowLow windowHigh
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have actual : SourceRetainedD3Calls layout.children.label caller root tree.parent edges seeded final after := by
    simpa only [labelAddress,parentSame] using calls
  have result := sourceRetainedD3Calls_currentOuterReads oldMemory different domain treeAddress childAddress
    intAddress revAddress graphAddress oldGraph oldReads reads
    (fun _ => (sourceRedSeqStateRegistration_levelTyped live init registration seed).1)
    (by simpa only [labelAddress] using rootLabel) oldMatching actual
  obtain ⟨childCell,intervalCell,current,currentGraph,currentMatching,currentReads,currentOuter⟩ := result.2.2.2.2
  have currentOperands := sourceCallerDfsTupleMemory_operands result.1.dfsTuple
  have oldOperands := sourceCallerDfsTupleMemory_operands oldMemory.dfsTuple
  have call : sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
      (label source) (label target) = some env := by
    simpa only [sourceDfsOuterCallEnvironment,currentOperands,oldOperands] using oldCall
  refine ⟨relocatedOuterLayout layout childCell intervalCell,tree,clock,env,current,
    labelAddress,treeAddress,childAddress,intAddress,revAddress,graphAddress,windowAddress,stackAddress,
    visitedAddress,parentSame,timeSame,lowSame,highSame,result.1,?_,currentMatching,call,currentReads,currentOuter⟩
  exact currentGraph

end LNF.Reducible.DfsD3
'''
Path('lnf/formal/LNF/Reducible/SourceCallerD3ConstructedOuterReads.lean').write_text(s)
