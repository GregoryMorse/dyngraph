import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfDryCallRestoreRows.lean');s=p.read_text();s=s.replace('private theorem caller_snapshotFrame {before captured registered inserted probed dryAfter after : OwnedHeap}', 'private theorem caller_snapshotFrame {before captured registered inserted probed : OwnedHeap}');p.write_text(s)
