import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal')
closed='Four roots normalize actual child/interval old-row restore enumerations and prove target dictionary plus every referenced row value equal to the rebuilt capture boundary, through registration, edge insertion, DFS, dry run and restore prefix, with rejection graph cleanup in the rejection pair. Row selection and key completeness are derived from actual restore and existing snapshot reads.'
domain='Ordinary BEFORE caller graph storage, private receiver ownership/excluded role and DFS snapshot reads; actual normal rebuild, prepared capture and explicitly stated caller phases. Named child or interval old-row restore runs immediately after restore prefix. No desired AFTER reads, saved contents, row selection/completeness, full UF payload/auxiliary-owner/separation or SourceOuterMemory premise. Fixed-vertex edge-update paper scope.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_rejectCleanup_childIntervalRestore: transport interval saved dictionary/rows through actual child restore and DFS interleave, then compose interval normalization; bind reverse/forest/loop and saved links through full caller chronology. Full rejection rollback, unrestricted adopting/tree-deleting histories, DFS-produced reads, DSU semantic invariants, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
s=(f/'source_uf_rebuild_caller_binding.py').read_text()
s=s.replace("MODULES=['SourceUfRebuildRegistrationRestore','SourceUfRebuildCallerRows']","MODULES=['SourceUfRebuildNormalizedRows']").replace("['UF_REBUILD_OWNERS_SOURCE_BINDING.json']","['UF_REBUILD_CALLER_SOURCE_BINDING.json']").replace("['SourceUfCallerRegistrationRestore','SourceUfDryCallRestoreRows','SourceUfDryRejectRows','SourceUfRebuildCapturePayload','SourceUfForestReceiver']","['SourceUfDryCallRestoreRows','SourceUfDryRejectRows','SourceUfSavedRowsNormalization','SourceUfInsertionRestore']").replace('len(roots)==5','len(roots)==4')
# Resolve module names from direct declarations rather than inventing dependency labels.
mods=[]
for name in ['sourceUfOldRowsRestoreRun_normalized','sourceUfInsertionRestore_oldRows']:
 for p in (f/'LNF/Reducible').glob('*.lean'):
  if ('theorem '+name+' ') in p.read_text():mods.append(p.stem);break
s=s.replace("['SourceUfDryCallRestoreRows','SourceUfDryRejectRows','SourceUfSavedRowsNormalization','SourceUfInsertionRestore']",repr(['SourceUfDryCallRestoreRows','SourceUfDryRejectRows']+mods))
a=s.index("'scope':");b=s.index("'whole_scope_closed':",a)
s=s[:a]+"'scope':"+repr(closed)+",'before_domain':"+repr(domain)+",'native_boundary':'Each named old-row restore follows the actual restore prefix immediately. Full sequential child/interleave/interval/reverse/forest/loop/link restore is a separate open obligation.',"+s[b:]
a=s.index("'residual':");b=s.index('}\nif __name__',a);s=s[:a]+"'residual':"+repr(residual)+s[b:]
s=s.replace("path=FORMAL/'UF_REBUILD_CALLER_SOURCE_BINDING.json'","path=FORMAL/'UF_REBUILD_NORMALIZED_ROWS_SOURCE_BINDING.json'").replace('Rebuild caller binding stale','Rebuild normalized rows binding stale').replace('Finite UF rebuild registration restoration and caller row binding passed','Finite UF rebuild normalized old-row restore binding passed')
(f/'source_uf_rebuild_normalized_rows_binding.py').write_text(s)
s=Path('/tmp/lnf-uf-rebuild-caller-register.py').read_text().replace("modules=['SourceUfRebuildRegistrationRestore','SourceUfRebuildCallerRows']","modules=['SourceUfRebuildNormalizedRows']").replace('len(roots)==5','len(roots)==4')
lines=s.splitlines()
for i,line in enumerate(lines):
 for name,value in [('closed',closed),('domain',domain),('residual',residual)]:
  if line.startswith(name+'='):lines[i]=name+'='+repr(value)
s='\n'.join(lines)+'\n'
s=s.replace('witnesses/uf_rebuild_owners/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_rebuild_caller/CONTROLLER_AUDIT_BOUNDARY.json').replace("witnesses/uf_rebuild_caller';","witnesses/uf_rebuild_normalized_rows';")
s=s.replace("['lnf-uf-rebuild-registration-restore-2.log','lnf-uf-rebuild-caller-rows-1.log']","['lnf-uf-rebuild-normalized-rows-2.log']")
s=s.replace('Two new modules passed under Lean4.35.0-rc3. Reused sourceUfForest_readField to resolve receiver read elaboration without a new sweep layer or statement weakening. Five roots discharge rebuild-derived registration/restore and DFS/dry/reject row-domain inputs.','One new module passed under Lean4.35.0-rc3. Corrected interval-order transcription in two proofs; no statement weakening. Four roots normalize actual row restore and establish exact dictionary/referenced-row equality at the capture boundary.')
s=s.replace('turn279','turn280').replace('actual UF rebuild registration restoration and caller row domains','actual UF rebuild normalized old-row restoration')
s=s.replace('Acceptance met for rebuild-derived registration/DSU forest restoration and actual DFS/dry/rejection saved-row domains; full caller restore and realization open.','Acceptance met for each named old-row restore immediately after prefix; full sequential caller restoration and realization open.')
s=s.replace('Both changed targets passed','Changed target passed').replace('two new modules','one new module').replace('Five Lean roots','Four Lean roots').replace('Registered five','Registered four').replace("'registered_new_roots':5","'registered_new_roots':4").replace("'next_lemma':'sourceUfRebuild_rejectCleanupRestorePrefix_childrenNormalized'","'next_lemma':'sourceUfRebuild_rejectCleanup_childIntervalRestore'")
s=s.replace('Compose rejection child normalization and remaining actual caller restore phases','Compose child restore, DFS interleave and interval restore in actual sequence')
Path('/tmp/lnf-uf-rebuild-normalized-register.py').write_text(s)
Path('/tmp/uf-rebuild-normalized-review.md').write_text('# Actual rebuild normalized row restore — R01 turn280\n\n'+closed+'\n\nExact domain: '+domain+'\n\nAcceptance: existing frame and row-domain lemmas protect saved data through actual caller phases. Normalize each actual old-row enumeration to captured DFS contents, derive completeness from snapshot key domains, then apply old-row restoration. Equality is to rebuilt capture boundary, not state before rebuilding. Each named row restore immediately follows prefix; interval roots do not yet describe interval restore after child restore/interleave. No whole caller rollback, DSU correctness or realization claim. Frozen originals, prior proofs and witness preserved; correction remains prepared/unapplied.\n\nResidual and next tactic: '+residual+'\n')
