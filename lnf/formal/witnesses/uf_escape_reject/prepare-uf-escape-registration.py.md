import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-paired-register.py').read_text()
s=s.replace("modules=['SourceUfRestorePairedRollback','SourceUfSnapshotObservations']","modules=['SourceUfRejectReturn','SourceUfEscapeReject']").replace('assert len(roots)==2','assert len(roots)==6')
a=s.index("closed='");b=s.index('observed=',a)
s=s[:a]+'''closed='sourceUfReject_dryEscape_snapshotObservations composes actual dry ESCAPE, conditional graph cleanup, complete prepared restore helper and rejected_ops increment with False/ValueError completion. All combined graph/DFS/loop/scheduler/UF parent-rank observations survive the counter write. Five supporting roots prove exact counter/completion and alias-safe attribute, subscript, native-set, nonattribute-object and auxiliary frames.'
domain='Original maintained backend/pred registry, auxiliary/self roles and exclusions, lp typing/separation/role71, forest72, payload/item typing, native integer graph rows/x-y reads and original forest coverage; actual preamble/paired insertion/DFS followed by normal ESCAPE rejection run. Native integer counter and Boolean error flag. No desired AFTER frame/content/read/storage or SourceOuterMemory premise. Graph sets extensional; aliased rows and x=y admitted by the underlying restoration theorem (actual dry dispatch may exclude x=y).'
residual='R01/D3/snapshot_binding partial. Next sourceUfReject_dryEscape_originalCounter: transport original rejected_ops read through capture, fixed registration, edge/DFS/dry/cleanup and helper using existing named-field frames, then apply the proved increment. Actual self.succ/self.pred binding, early rejection/fallback/rebuild, original forest coverage/DSU role71 from chronological construction and Jungle/graph/read/self/operand/semantic-node layout remain open. Recursive source binding pending preserved 256MiB failure; new finite AST leaf does not discharge it. D1/D2, repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
''' +s[b:]
s=s.replace('witnesses/uf_restore_set_frames/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_restore_paired_observations/CONTROLLER_AUDIT_BOUNDARY.json')
s=s.replace("a=f/'witnesses/uf_restore_paired_observations'","a=f/'witnesses/uf_escape_reject'")
s=s.replace("['lnf-uf-helper-paired-2.log','lnf-uf-snapshot-observations-1.log']","['lnf-uf-reject-return-2.log','lnf-uf-escape-reject-2.log']")
s=s.replace('turn247','turn248').replace('complete helper paired rollback and snapshot observations','complete dry ESCAPE rejection and counter/return')
s=s.replace('two public roots','six public roots').replace('No source/checker/guard/cap changed','No runtime source or existing checker/guard/cap changed')
s=s.replace('Acceptance met for graph rollback plus normal-helper snapshot observations. Actual rejection dispatch and chronological caller composition remain open; recursive binding pending resource failure.','Acceptance met for complete normal dry-ESCAPE rejection snapshot observations and helper-entry counter increment/completion. Original counter conservation, other rejection paths and chronological caller composition remain open; recursive binding pending resource failure.')
s=s.replace('Two Lean roots registered','Six Lean roots registered').replace('two focused-pass Lean roots','six focused-pass Lean roots')
s=s.replace("'registered_new_roots':2","'registered_new_roots':6")
s=s.replace('sourceUfReject_rejectionDispatch','sourceUfReject_dryEscape_originalCounter')
s=s.replace('Bind actual rejection dispatch, cleanup/helper and counter/return chronology to combined normal-helper snapshot observations','Derive original rejected_ops conservation through actual source phases, then compose exact counter increment/return with snapshot observations')
Path('/tmp/lnf-uf-escape-register.py').write_text(s)
