import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfDryCallRestoreRows.lean');s=p.read_text().replace('by simp [SnapshotPayloadRegion]', 'by simp [SnapshotPayloadRegion,restoreTemporaryRole]');p.write_text(s)
