import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-reject-restore-register.py').read_text()
s=s.replace("modules=['SourceUfRestoreGraphFrames','SourceUfRejectRestoreGraph']","modules=['SourceUfRestorePairedRollback','SourceUfSnapshotObservations']")
start=s.index("closed='");end=s.index('observed=',start)
s=s[:start]+'''closed='sourceUfReject_restoreHelper_pairedRollback derives empty fixed-vertex registration and actual had-edge flags from the source preamble, then restores both graph dictionary objects and every original row integer membership through the COMPLETE normal helper. sourceUfReject_restoreHelper_snapshotObservations combines graph rollback with existing DFS, loop/scheduler and UF forest parent/rank restoration.'
domain='Original maintained backend/pred registry, loop/self roles and exclusions, lp typing/separation/role71, forest72, payload reads/item typing; original native integer graph rows and x/y reads; actual preamble, paired insertion, DFS, dry call, conditional cleanup and normal helper runs. Combined theorem additionally requires original forest key coverage. No desired AFTER frame/read/content/storage or SourceOuterMemory premise. Aliased rows and x=y allowed; graph sets restored extensionally.'
residual='R01/D3/snapshot_binding partial; recursive source binding pending preserved 256MiB failure. Next sourceUfReject_rejectionDispatch: bind actual rejection branch, cleanup/helper and rejected_ops increment/return chronology to the combined snapshot observations. Actual self.succ/self.pred receiver binding, original forest coverage/DSU role71 from chronological construction, Jungle/graph/read/self/operand/semantic-node layout remain open. Fallback/rebuild, D1/D2, repair/caller, totality, physical/cost and both papers incomplete. Correction prepared/unapplied; general_restoration_proved=false.'
''' + s[end:]
s=s.replace('witnesses/uf_reject_restore_graph','witnesses/uf_restore_paired_observations')
s=s.replace("['lnf-uf-helper-graph-frames-4.log','lnf-uf-reject-restore-graph-2.log']","['lnf-uf-helper-paired-2.log','lnf-uf-snapshot-observations-1.log']")
s=s.replace('turn246','turn247').replace('original caller to complete restore-helper graph frame','complete helper paired rollback and snapshot observations')
s=s.replace('Lean acceptance met for complete helper graph dictionary preservation. Recursive binding check pending resource failure; paired rollback/guard composition and chronological caller/rejection composition remain open.','Acceptance met for graph rollback plus normal-helper snapshot observations. Actual rejection dispatch and chronological caller composition remain open; recursive binding pending resource failure.')
s=s.replace('One new changed target passed; prior unchanged helper result reused','Two changed targets passed; existing helper results reused')
s=s.replace('one new module, all logs/SHA','two new modules, all logs/SHA')
s=s.replace('Compose derived whole-helper graph frame with paired rollback and actual fixed-vertex preamble guards','Bind actual rejection dispatch, cleanup/helper and counter/return chronology to combined normal-helper snapshot observations')
s=s.replace('sourceUfReject_restoreHelper_pairedRollback\',\'recursive_binding_validation','sourceUfReject_rejectionDispatch\',\'recursive_binding_validation')
Path('/tmp/lnf-uf-paired-register.py').write_text(s)
