import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceCallerAcceptedNonAdoptingSnapshot.lean')
s=p.read_text().replace('    simp [sourceTreeParentRead,attributes,field,readSubscript,same]','    cases key <;> simp [sourceTreeParentRead,attributes,field,readSubscript,same]').replace('simp only [List.mem_cons,List.mem_singleton] at member','simp only [List.mem_cons,List.not_mem_nil,or_false] at member')
p.write_text(s)
