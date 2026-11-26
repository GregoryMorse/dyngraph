import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceCallerRetainedD3History.lean');s=p.read_text()
old=Path('lnf/formal/LNF/Reducible/SourceCallerInsertionGraphInput.lean').read_text()
a=old.index('private theorem graphFrame_graphInputReads');b=old.index('theorem sourceRedSeqInsertionRun_fixedVertex',a)
s=s.replace('theorem sourceRetainedD3Calls_snapshotGraphReads',old[a:b]+'theorem sourceRetainedD3Calls_snapshotGraphReads',1)
p.write_text(s)
