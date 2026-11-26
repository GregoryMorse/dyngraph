import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import re
f=Path('lnf/formal/LNF/Reducible')
modules=['SourceDfsSnapshotProbeStatements','SourceDfsSnapshotInsertionPending','SourceDfsSnapshotInsertionBody','SourceDfsSnapshotInsertionRun']
texts=[(f/(m+'.lean')).read_text() for m in modules]
names=[n for s in texts for n in re.findall(r'^theorem (\w+)',s,re.M)]
mapping={n:'ufLinks_'+n for n in names}
mapping.update({'SnapshotPayloadFrame':'UfLinkPayloadFrame','SnapshotPayloadRegion':'UfLinkPayloadRegion'})
for n in ['trans','private','allocate','role']:mapping['snapshotPayloadFrame_'+n]='ufLinkPayloadFrame_'+n
base='''import LNF.Reducible.SourceCallerInsertionDfs
import LNF.Reducible.SourceUfCallerRegistrationRestore

/-! Necessary finite UF restore-input bridge. Exact original insertion proof
    structure is reused for roles90/91/92 allocated by prepared UF capture.
    Actual reachable receiver provenance, never generic history, protects them. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def UfLinkPayloadRegion : StorageRole → Prop
  | .privateStorage token => token ∈ [90,91,92]
  | _ => False

def UfLinkPayloadFrame (before after : OwnedHeap) : Prop := StoredRegionFrame before after UfLinkPayloadRegion

private theorem ufLinkPayloadFrame_trans {before middle after : OwnedHeap}
    (first : UfLinkPayloadFrame before middle) (second : UfLinkPayloadFrame middle after) : UfLinkPayloadFrame before after :=
  storedRegionFrame_trans first second

private theorem ufLinkPayloadFrame_private {before after : OwnedHeap} (frame : PrivateStorageFrame before after) : UfLinkPayloadFrame before after := by
  intro address role owned member
  cases role <;> simp only [UfLinkPayloadRegion] at member
  exact frame _ _ owned

private theorem ufLinkPayloadFrame_allocate {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before address role object = some after) : UfLinkPayloadFrame before after :=
  ufLinkPayloadFrame_private (privateStorageFrame_allocation live run)

private theorem ufLinkPayloadFrame_role {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (frame : RoleHeapFrame before.owners before.heap after role) (excluded : ¬ UfLinkPayloadRegion role) :
    UfLinkPayloadFrame before ⟨after,before.owners⟩ := by
  apply storedRegionFrame_ofRole frame
  intro other member same
  subst other
  exact excluded member

end LNF.Reducible.DfsD3
'''
for s in texts:
 s=re.sub(r'^import .*\n','',s,flags=re.M)
 # Skip the old final contents corollary; the necessary frame is composed below.
 if 'theorem sourceInsertionLiteral_snapshotContents' in s:
  s=s[:s.index('theorem sourceInsertionLiteral_snapshotContents')]+'end LNF.Reducible.DfsD3\n'
 s=re.sub(r'\b('+'|'.join(sorted(map(re.escape,mapping),key=len,reverse=True))+r')\b',lambda m:mapping[m.group()],s)
 s=re.sub(r'^theorem ', 'private theorem ',s,flags=re.M)
 base+='\n'+s
base+='''
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionDfsRun_ufLinkFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    UfLinkPayloadFrame before after := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have initial : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using callerGraphStorage_successors storage
    have joint := maintainedStorage_currentJoint initial rfl graphReads
    have memory := jointBackendStorage_outerMemory joint reads
    exact ufLinks_sourceInsertionLiteral_snapshotFrame initial memory parents pre post actual

end LNF.Reducible.DfsD3
'''
(f/'SourceUfDfsLinkFrame.lean').write_text(base)
