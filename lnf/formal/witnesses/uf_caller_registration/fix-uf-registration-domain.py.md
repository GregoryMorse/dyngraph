import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfRegistrationDomain.lean');s=p.read_text()
start=s.index('  have state :');end=s.index('\n  exact state ▸ current',start)
state=s[start:end]
s=s[:start]+s[end:]
pos=s.index('  have current :')
s=s[:pos]+state+'\n'+s[pos:]
s=s.replace('by simpa only [owners] using ownedTreeAttributeAssign_live storage.core.live run','by rw [state]; exact ownedTreeAttributeAssign_live storage.core.live run')
s=s.replace('have o1 : _ := by simpa only [ownedTreeAttributeAssign_owners value] using itemOwned','have o1 := (congrFun (ownedTreeAttributeAssign_owners value) item).trans itemOwned')
s=s.replace('have o2 : _ := by simpa only [ownedTreeAttributeAssign_owners parent] using o1','have o2 := (congrFun (ownedTreeAttributeAssign_owners parent) item).trans o1')
s=s.replace('sourceOfflineDsuForest _ lp = some forest','sourceOfflineDsuForest typeHeap lp = some forest')
p.write_text(s)
