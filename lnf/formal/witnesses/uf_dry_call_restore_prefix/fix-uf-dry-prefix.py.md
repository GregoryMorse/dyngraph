import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfDryCallRestorePrefix.lean');s=p.read_text().replace('protected','preserved')
s=s.replace('    simpa only [UfInsertionOuterSavedMemory, owners] using outer','''    exact ⟨by simpa only [owners] using outer.forest,
      by simpa only [owners] using outer.linksOwned,
      fun link member => by simpa only [owners] using outer.rows link member,
      by simpa only [owners] using outer.parents,
      by simpa only [owners] using outer.types,
      by simpa only [owners] using outer.counts,
      by simpa only [owners] using outer.tuple⟩''')
p.write_text(s)
