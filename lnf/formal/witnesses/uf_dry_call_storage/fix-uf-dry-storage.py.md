import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfDryCallStorage.lean')
s=p.read_text().replace('| set run tail ih =>\n    have currentLive', '| @set before after middle method receiver value run tail ih =>\n    have currentLive').replace('TreeFieldRegistry ⟨_,before.owners⟩ tree', 'TreeFieldRegistry ⟨middle,before.owners⟩ tree')
p.write_text(s)
