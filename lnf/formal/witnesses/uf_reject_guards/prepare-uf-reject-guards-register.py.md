import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import re
p=Path('/tmp/lnf-uf-reject-whole-register.py').read_text()
changes={'source_uf_dry_reject_rows_binding':'source_uf_dry_reject_sequence_binding','source_uf_dry_reject_sequence_binding':'source_uf_dry_reject_whole_helper_binding','source_uf_dry_reject_whole_helper_binding':'source_uf_reject_guards_binding','UF_DRY_REJECT_ROWS_SOURCE_BINDING':'UF_DRY_REJECT_SEQUENCE_SOURCE_BINDING','UF_DRY_REJECT_SEQUENCE_SOURCE_BINDING':'UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING','UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING':'UF_REJECT_GUARDS_SOURCE_BINDING','SourceUfDryRejectWholeHelper':'SourceUfRejectGuardBinding','witnesses/uf_dry_reject_sequence':'witnesses/uf_dry_reject_whole_helper','witnesses/uf_dry_reject_whole_helper':'witnesses/uf_reject_guards','lnf-uf-reject-whole-helper-2.log':'lnf-uf-reject-guards-2.log'}
p=re.sub('|'.join(re.escape(k) for k in changes),lambda m:changes[m[0]],p)
p=p.replace('assert len(roots)==1','assert len(roots)==2')
closed='Actual native preamble derives newly_added=[] and registered=captured from original endpoint presence through real snapshot capture. Recorded had_succ/had_pred equal original successor/predecessor memberships. Native add followed by the correctly conditional discard restores EVERY integer membership and native row uniqueness, allowing changed enumeration.'
domain='Prepared unapplied correction; fixed-vertex endpoints, explicit succ/pred receiver parameters. BEFORE dictionary typing, successor x/y reads, predecessor y read and native integer rows; actual capture, short-circuit native membership reads and complete registration run. No AFTER/storage/content oracle or SourceOuterMemory. Separate native row rollback assumes actual consecutive add/conditional-discard normal runs; it does not assert graph preservation across the intervening DFS/dry/helper path.'
residual='R01/D3/snapshot_binding partial. Next sourceUfReject_graphRows_afterDry: derive graph dictionary/row protection across actual incremental DFS and dry calls, then compose paired add/recorded-flag cleanup with sourceUfReject_nativeRowRollback for every graph row. Bind cleanup/helper/counter/return order and concrete reject dispatch, reusing complete helper observations. Self.succ/self.pred and original forest coverage/DSU role71 must be bound to legal history. Chronological Jungle/graph/read/self/operand/semantic-node layout, full rejection/fallback/rebuild, D1/D2, repair/caller, totality, physical/cost and both papers remain open. Witness/prior proofs retained; correction prepared/unapplied.'
lines=p.splitlines()
for i,line in enumerate(lines):
 for key,value in [('closed',closed),('domain',domain),('residual',residual)]:
  if line.startswith(key+'='):lines[i]=key+'='+repr(value)
p='\n'.join(lines)+'\n'
p=p.replace('turn240','turn241').replace('complete UF helper observations after actual reject cleanup','fixed-vertex UF preamble and native row rollback')
p=p.replace('One changed target passed after explicit cleanup attribute references were supplied; failed log retained. One complete normal helper root after actual cleanup; concrete reject caller/graph/guard and totality remain partial.','One changed target passed after supplying native guard value parameters and using pinned core list/object injection lemmas; failed log retained. Two public roots; fixed-vertex preamble and native row rollback, chronological graph and whole rejection partial.')
p=p.replace('Acceptance met for complete normal helper restoration after actual cleanup, including forest/link and loop suffixes; concrete rejection branch and whole claims remain open.','Acceptance met for native preamble/registration and extensional native row rollback; chronological graph rollback and concrete rejection remain open.')
p=p.replace('One root/versioned binding','Two roots/versioned binding').replace("'registered_new_roots':1","'registered_new_roots':2")
p=p.replace('sourceUfReject_fixedVertex_guardBinding','sourceUfReject_graphRows_afterDry')
p=p.replace("'acceptance':'Bind actual fixed-vertex preamble guards and rejection graph/helper/counter/return order'","'acceptance':'Derive chronological graph protection then compose paired add/recorded-flag cleanup; bind helper/counter/return order'")
p=p.replace('One root/versioned binding','Two roots/versioned binding')
Path('/tmp/lnf-uf-reject-guards-register.py').write_text(p)
