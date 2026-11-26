import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceCallerSeedRetainedRejection.lean')
s=p.read_text().replace('⟨cell,values,reference,typed,childRow⟩,⟨other,intervals,otherReference,otherTyped,intervalRow⟩','⟨cell,values,reference,typed,rfl⟩,⟨other,intervals,otherReference,otherTyped,rfl⟩')
p.write_text(s)
