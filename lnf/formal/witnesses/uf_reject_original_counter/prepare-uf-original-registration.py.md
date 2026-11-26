import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-escape-register.py').read_text()
s=s.replace("modules=['SourceUfRejectReturn','SourceUfEscapeReject']","modules=['SourceUfRejectOriginalCounter','SourceUfRejectOriginalObservations']").replace('assert len(roots)==6','assert len(roots)==3')
a=s.index("closed='");b=s.index('observed=',a)
s=s[:a]+'''closed='sourceUfInsertionRestore_counterFrame derives helper count conservation. sourceUfReject_dryEscape_originalCounter derives final rejected_ops = original count + 1 through actual capture, fixed registration, edge/DFS/dry/cleanup/helper and increment. sourceUfReject_dryEscape_completeObservations conjoins this exact original-count result with all graph/DFS/loop/scheduler/UF snapshot observations and False/ValueError completion.'
domain='Previous original maintained backend/pred, auxiliary/self roles/exclusions, lp typing/separation/role71, forest72, payload/item and forest-key domains; native integer graph rows/x-y reads; actual normal preamble/edge/DFS/ESCAPE rejection; native Boolean error flag. Added BEFORE integer rejected_ops read and self token != 0 to separate the DFS scratch frame. This is a finite necessary caller-layout premise, still to derive chronologically. No desired AFTER count/read/equality/frame/storage or SourceOuterMemory.'
residual='R01/D3/snapshot_binding partial. Next sourceUfReject_dryEscape_graphReceiverBinding: derive actual self.succ/self.pred receiver reads at candidate/cleanup evaluation points from original attribute reads using capture, native edit, DFS observer and dry named-field frames; compose helper/tail fields. Chronological constructor derivation, original forest coverage/DSU role71 and scratch separation, early rejection/fallback/rebuild, Jungle/clock/current semantic-node layout remain open. Recursive source binding pending preserved 256MiB failure; finite leaf hashes do not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
''' +s[b:]
s=s.replace('witnesses/uf_restore_paired_observations/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_escape_reject/CONTROLLER_AUDIT_BOUNDARY.json')
s=s.replace("a=f/'witnesses/uf_escape_reject'","a=f/'witnesses/uf_reject_original_counter'")
s=s.replace("['lnf-uf-reject-return-2.log','lnf-uf-escape-reject-2.log']","['lnf-uf-original-counter-2.log','lnf-uf-original-observations-1.log']")
s=s.replace('turn248','turn249').replace('complete dry ESCAPE rejection and counter/return','original counter and complete ESCAPE observations')
s=s.replace('six public roots','three public roots').replace('Six Lean roots registered','Three Lean roots registered').replace('six focused-pass Lean roots','three focused-pass Lean roots')
s=s.replace("'registered_new_roots':6","'registered_new_roots':3")
s=s.replace('Acceptance met for complete normal dry-ESCAPE rejection snapshot observations and helper-entry counter increment/completion. Original counter conservation, other rejection paths and chronological caller composition remain open; recursive binding pending resource failure.','Acceptance met for original count + 1 together with snapshot/completion observations. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure.')
s=s.replace('sourceUfReject_dryEscape_originalCounter\',\'recursive_binding_validation','sourceUfReject_dryEscape_graphReceiverBinding\',\'recursive_binding_validation')
s=s.replace('Derive original rejected_ops conservation through actual source phases, then compose exact counter increment/return with snapshot observations','Derive actual self.succ/self.pred receiver reads at candidate/cleanup source evaluation points from original reads and actual source frames')
Path('/tmp/lnf-uf-original-register.py').write_text(s)
