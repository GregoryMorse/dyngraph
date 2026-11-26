import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceCallerSeedOuterReads.lean');s=p.read_text()
base=s.split('theorem sourceRedSeqStateRegistration_seedOuterReads',1)[1].split(' := by',1)[0]
head='theorem sourceRedSeqStateRegistration_seedOuterMemory'+base
head=head.replace('SourceOuterReads layout none source target after.heap env tree clock','SourceOuterReads layout none source target after.heap env tree clock ∧\n      SourceOuterMemory layout none source target successors after env tree clock')
body=''' := by
  obtain ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads⟩ :=
    sourceRedSeqStateRegistration_seedOuterReads live init registration label injective virtualLabel rootLabel
      covered scope seed source target window stack visited startupTime windowLow windowHigh
  have shaped : CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals
      layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress,childAddress,intAddress,revAddress,graphAddress] using memory.storage
  have outer := jointBackendStorage_outerMemory
    (maintainedStorage_currentJoint (callerGraphStorage_successors shaped) rfl graphReads) reads
  exact ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer⟩

'''
s=s.replace('\nend LNF.Reducible.DfsD3\n','\n'+head+body+'end LNF.Reducible.DfsD3\n');p.write_text(s)
