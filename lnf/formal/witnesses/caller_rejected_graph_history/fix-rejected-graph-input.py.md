import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceCallerRejectedGraphInput.lean')
p.write_text(p.read_text().replace('semanticMemory.dictionary,','semanticMemory.dictionaryTyped,'))
