import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal')
closed='Actual DSU constructor dictionary insertion proves every populated forest key occurs in its order, including repeated keys. Traversal/return and rebuild/counter frames preserve completeness and derive referenced-item typing. Actual prepared capture, explicit DSU operations and saved-link restoration restore every populated rebuilt forest item parent/rank.'
domain='Constructor root uses actual constructor only; sweep roots use ordinary BEFORE maintained backend storage and predecessor registry. Final composition uses SAME actual sweep, counter suffix, prepared capture, DSU operation phase and saved-link restore. No desired AFTER fields, contents, frames, ownership, domain equalities or SourceOuterMemory premises.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_sweepCounterAuxiliaryOwners: derive parent/type/private receiver/forest owners from actual seed allocations and transport through sweep/counter frames; compose existing registrationOperations_savedForest with produced full payload, item typing and complete order. Whole caller interleavings, unrestricted adopting/tree-deleting histories, DFS-produced reads, DSU semantic invariants, D1/D2 repair/caller, physical/library/cost/totality and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
s=(f/'source_uf_rebuild_capture_links_binding.py').read_text()
s=s.replace('Finite actual UF sweep forest/value and prepared link capture composition.','Finite actual UF forest order completeness and explicit DSU restore composition.')
s=s.replace("MODULES=['SourceUfSweepForestFrame','SourceUfSweepForestItems','SourceUfRebuildCaptureLinks']","MODULES=['SourceUfForestOrderComplete','SourceUfRebuildForestRestore']")
s=s.replace("['UF_REBUILD_CAPTURE_PAYLOAD_SOURCE_BINDING.json']","['UF_REBUILD_CAPTURE_LINKS_SOURCE_BINDING.json']")
s=s.replace("['SourceUfNamedFields','SourceUfSweepSeedDsuPrefix','SourceUfSweepDisjointSetRows','SourceUfInsertionLinks']","['SourceUfInsertionLinks','SourceUfMakeSetFrames','SourceOfflineDsuConstructor']")
s=s.replace('len(roots)==9','len(roots)==6')
start=s.index("'scope':")
end=s.index("'whole_scope_closed':",start)
s=s[:start]+"'scope':"+repr(closed)+",'before_domain':"+repr(domain)+",'native_boundary':'Native logical dictionary/attribute/allocation and existing DSU operation semantics; explicit DSU operation phase only. Registration interleavings and whole caller restoration remain separate.',"+s[end:]
start=s.index("'residual':")
end=s.index('}\nif __name__',start)
s=s[:start]+"'residual':"+repr(residual)+s[end:]
s=s.replace("path=FORMAL/'UF_REBUILD_CAPTURE_LINKS_SOURCE_BINDING.json'","path=FORMAL/'UF_REBUILD_FOREST_RESTORE_SOURCE_BINDING.json'")
s=s.replace('Rebuild capture links binding stale','Rebuild forest restore binding stale').replace('Finite UF forest/value and prepared link capture binding passed','Finite UF forest completeness and explicit DSU restoration binding passed')
(f/'source_uf_rebuild_forest_restore_binding.py').write_text(s)
s=Path('/tmp/lnf-uf-capture-links-register.py').read_text()
s=s.replace("modules=['SourceUfSweepForestFrame','SourceUfSweepForestItems','SourceUfRebuildCaptureLinks']","modules=['SourceUfForestOrderComplete','SourceUfRebuildForestRestore']").replace('len(roots)==9','len(roots)==6')
lines=s.splitlines()
for i,line in enumerate(lines):
 for name,value in [('closed',closed),('domain',domain),('residual',residual)]:
  if line.startswith(name+'='):lines[i]=name+'='+repr(value)
s='\n'.join(lines)+'\n'
s=s.replace('witnesses/uf_rebuild_capture_payload/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_rebuild_capture_links/CONTROLLER_AUDIT_BOUNDARY.json').replace("witnesses/uf_rebuild_capture_links';","witnesses/uf_rebuild_forest_restore';")
s=s.replace("['lnf-uf-sweep-forest-frame-1.log','lnf-uf-sweep-forest-items-2.log','lnf-uf-rebuild-capture-links-1.log']","['lnf-uf-forest-order-complete-1.log','lnf-uf-rebuild-forest-restore-2.log']")
s=s.replace('Three changed targets passed under Lean4.35.0-rc3. Constructor composition initially needed explicit naming of its prefixed heap; fixed without statement weakening. Nine roots derive actual forest/table separation, preserved item values/typing and complete prepared capture link observations.','Two changed targets passed under Lean4.35.0-rc3. Fixed variable substitution after dictionary injectivity without statement weakening. Six roots derive constructor forest enumeration completeness and restore every populated rebuilt forest item through the explicit DSU phase.')
s=s.replace('turn276','turn277').replace('actual UF forest/value preservation and prepared link capture','actual UF complete forest enumeration and explicit DSU restoration')
s=s.replace('Acceptance met for actual forest/item typing and link/non-link capture; forest key-order completeness, full restore/caller and realization open.','Acceptance met for actual complete forest enumeration and explicit DSU phase restoration; registration interleavings, whole caller and realization open.')
s=s.replace('Three changed targets passed','Two changed targets passed').replace('three new modules','two new modules').replace('Nine Lean roots','Six Lean roots').replace('Registered nine','Registered six').replace("'registered_new_roots':9","'registered_new_roots':6")
s=s.replace("'next_lemma':'sourceOfflineDsuConstructor_forestOrderComplete'","'next_lemma':'sourceUfRebuild_sweepCounterAuxiliaryOwners'")
s=s.replace('Derive actual forest order completeness and compose full restoration/caller','Derive actual constructor auxiliary ownership and compose registration restoration')
Path('/tmp/lnf-uf-forest-restore-register.py').write_text(s)
Path('/tmp/uf-forest-restore-review.md').write_text('# Actual complete forest enumeration and explicit DSU restoration — R01 turn277\n\n'+closed+'\n\nExact domain: '+domain+'\n\nAcceptance: pinned focused Lean proves actual constructor dictionary insertion covers every populated key, transports that invariant through actual sweep and counter transitions, and composes existing capture/operations/restore theorem for every referenced item. No unchanged after-state is assumed. Explicit DSU operation phase only; arbitrary caller registration/rebuild interleavings are not covered. Recursive source gate pending preserved resource failure; finite checks cannot discharge it. Original witness, sources, proofs and prepared correction preserved; no whole ledger promotion.\n\nResidual and next tactic: '+residual+'\n')
