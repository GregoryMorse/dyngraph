import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceCallerRejectedGraphHistory.lean')
p.write_text('import LNF.Reducible.SourceCallerSeedInsertionRollback\n'+p.read_text())
