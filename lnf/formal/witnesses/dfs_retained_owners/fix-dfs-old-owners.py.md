import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceDfsRetainedOwners.lean')
s=p.read_text().replace('exact maintainedHistory_oldOwners current (snapshotComprehension_history current copy)','intro address role owned\n    exact maintainedHistory_oldOwners current (snapshotComprehension_history current copy) address role owned')
p.write_text(s)
