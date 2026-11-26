from pathlib import Path
import ast,re
f=Path('lnf/formal')
modules=['SourceUfTreeFallbackReject']
closed='sourceUfFallbackReject_dispatchBinding binds the concrete prepared x!=y/tree-parent-equals-x fallback branch: actual caller dfs_tree and pred reads, fallback counter read/increment, last_size read, caught actual rebuild failure, recorded-flag graph cleanup, full saved.tuple restore and reject return. It composes full original graph/backend snapshot observations with original rejected_ops+1 and returnedFalse/raisedIrreducible completion.'
domain='Fixed registered-vertex edge updates; native original backend/both graph registries, payload reads, typed captured items, caller/auxiliary/loop-parent/forest ownership, original forest completeness, rejected_ops read and non-frame token; actual preamble, paired insertion, incremental DFS and SourceUfTreeFallbackRejectRun. Its chronological guard reads are execution premises, not desired output premises. Graph observation equality is integer membership, not enumeration order; snapshot observations are the explicit UfRollbackSnapshotObservations projection, not arbitrary physical heap equality. No desired AFTER reads/owners/contents/frames or SourceOuterMemory.'
residual='R01/D3/snapshot_binding partial. Next sourceUfForeignFallbackReject_savedInputs: transport original snapshot/native domains across an actual FOREIGN dry-run call before fallback, then reuse caught-rebuild/helper/tail results and bind the second dispatch path. Whole-D3 early guards remain distinct from adopting insertion followed by UF rejection. Native legal caller histories and BEFORE-domain derivations, other failure modes and execution totality remain open. DSU semantics, D1/D2 repair/caller, physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
s=Path('/tmp/lnf-fallback-complete-register.py').read_text().replace('turn298','turn299')
s=s.replace("a=f/'witnesses/uf_fallback_complete_observations'","a=f/'witnesses/uf_tree_fallback_reject'")
s=s.replace('witnesses/uf_fallback_graph_rollback/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_fallback_complete_observations/CONTROLLER_AUDIT_BOUNDARY.json')
for name,value in [('modules',modules),('closed',closed),('domain',domain),('residual',residual)]:
 pattern=r'modules=\[[^\n]+\]' if name=='modules' else r'^'+name+r'=[^\n]+'
 s=re.sub(pattern,lambda m:name+'='+repr(value),s,count=1,flags=re.M)
s=s.replace('len(roots)==6','len(roots)==1').replace("'registered_new_roots':6","'registered_new_roots':1")
s=s.replace(repr(['lnf-fallback-helper-graph-1.log','lnf-fallback-restore-graph-1.log','lnf-fallback-snapshot-observations-1.log','lnf-fallback-original-counter-1.log']),repr(['lnf-tree-fallback-reject-1.log']))
s=re.sub(r"'notes':'[^']*'",lambda m:"'notes':"+repr('One changed module and one general public root passed pinned Lean4.35.0-rc3: 1 compiled/601 exact cache hits. Concrete tree-edge dispatch/caught-rebuild rejection only; FOREIGN path and whole scopes remain open. Recursive source gate remains pending preserved256MiB failure.'),s,count=1)
a=s.index("review='R01");b=s.index("\nrow['remaining']",a)
s=s[:a]+"review='R01 turn299 concrete tree-edge fallback dispatch/catch: '+closed+' Exact domain: '+domain+' Acceptance: original graph/backend observations, original rejection counter increment and completion through the guarded caught exception path. Focused kernel pass; whole scopes partial. Whole-D3 review: paper non-adopting insertion/non-tree deletion are distinct from adopting insertion followed by UF rejection; this root closes one prepared UF caller branch, not whole D3 or arbitrary physical equality. Residual: '+residual"+s[b:]
s=s.replace('complete failing-fallback snapshot and original counter observations','concrete tree-edge fallback dispatch/catch')
s=s.replace('Bind concrete prepared fallback dispatch/catch and receiver addresses to chronological restoration runs, then review whole D3','Bind FOREIGN dry-run fallback after protecting captured state and native domains across the actual call')
s=s.replace("'next_lemma':'sourceUfFallbackReject_dispatchBinding'","'next_lemma':'sourceUfForeignFallbackReject_savedInputs'")
a=s.index("progress='# Current proof state");b=s.index('\nassert len(progress.split())',a)
p='''# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn299; reducible first; manual pauses only. Previous turn: verified progress. Correction prepared/unapplied; original witness preserved.

Closed: sourceUfFallbackReject_dispatchBinding. New SourceUfTreeFallbackRejectRun binds x!=y, actual caller dfs_tree/pred reads selecting the tree-edge fallback, actual fallback counter/cost reads, failed native rebuild, caught ValueError path to conditional graph cleanup, saved.tuple full restore and rejection return. Composing existing roots yields full UfRollbackSnapshotObservations, original rejected_ops+1 and logical return/raise completion.

Exact domain: fixed registered vertices; original native backend/both graph registries, payload reads/typed items, auxiliary/caller/loop-parent/forest ownership, forest completeness and original counter read; actual preamble/paired insertion/incremental DFS then concrete branch. No desired AFTER reads/owners/frames/contents, SourceOuterMemory or unchanged-state premise. Observations concern named snapshot fields and integer graph membership, not arbitrary physical equality or set enumeration order.

Acceptance met: one general root passed Lean4.35.0-rc3, 1 compiled/601 exact cache hits. Finite source/AST binding and evidence: witnesses/uf_tree_fallback_reject. Whole statuses remain partial; recursive binding gate pending preserved256MiB failure.

AUDITBOUNDARY

Whole-D3 review: paper non-adopting insertion/non-tree deletion guards are separate from adopting insertion followed by UF rejection. This closes the prepared tree-edge fallback branch, not all caller histories or whole D3. FOREIGN fallback, other failure modes and native BEFORE-domain derivations remain.

Next exact lemma/tactic: sourceUfForeignFallbackReject_savedInputs — invert actual FOREIGN dry-call dispatch/allocation/loop; reuse sourceUfDryCall_savedInputs and native graph/caller frames; transport captured observations and original counter to fallback entry, then compose caught-rebuild/helper/tail results.

Residual: whole R01/D3/snapshot_binding, chronological legal caller domains, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers. general_restoration_proved=false.
'''
s=s[:a]+'progress='+repr(p).replace('AUDITBOUNDARY',"Controller boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Current batch awaits trusted capture/controller audit.")+'\n'+s[b:]
s=s.replace('Registered six successfully compiled Lean roots','Registered one successfully compiled Lean root')
Path('/tmp/lnf-tree-fallback-register.py').write_text(s)
s=(f/'source_uf_fallback_complete_observations_binding.py').read_text()
s=re.sub(r'^MODULES=.*',lambda m:'MODULES='+repr(modules),s,count=1,flags=re.M)
s=s.replace("['UF_FALLBACK_GRAPH_ROLLBACK_SOURCE_BINDING.json']","['UF_FALLBACK_COMPLETE_OBSERVATIONS_SOURCE_BINDING.json']").replace('len(roots)==6','len(roots)==1')
s=s.replace("path=FORMAL/'UF_FALLBACK_COMPLETE_OBSERVATIONS_SOURCE_BINDING.json'","path=FORMAL/'UF_TREE_FALLBACK_REJECT_SOURCE_BINDING.json'")
tree=ast.parse(s);replacements=[];lines=s.splitlines(keepends=True)
for node in ast.walk(tree):
 if isinstance(node,ast.Dict):
  for key,value in zip(node.keys,node.values):
   if isinstance(key,ast.Constant) and isinstance(value,ast.Constant) and key.value in ['scope','before_domain','native_boundary','residual']:
    text={'scope':closed,'before_domain':domain,'native_boundary':'Concrete guarded tree-edge fallback caught-rebuild rejection; FOREIGN entry and arbitrary legal histories remain separate.','residual':residual}[key.value]
    start=sum(map(len,lines[:value.lineno-1]))+value.col_offset;end=sum(map(len,lines[:value.end_lineno-1]))+value.end_col_offset;replacements.append((start,end,repr(text)))
for a,b,text in sorted(replacements,reverse=True):s=s[:a]+text+s[b:]
s=s.replace('Finite fallback complete-observations binding passed','Finite tree-edge fallback rejection binding passed')
s=s.replace('import hashlib,json,re','import ast,hashlib,json,re')
s=s.replace('    predecessors={};modules={}', '''    parsed=ast.parse((REPO/'lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_text())
    insertion=next(n for n in ast.walk(parsed) if isinstance(n,ast.FunctionDef) and n.name=='insert_edge')
    fallback=next(n for n in insertion.body if isinstance(n,ast.FunctionDef) and n.name=='fallback')
    guards=[n for n in insertion.body if isinstance(n,ast.If)]
    require(ast.unparse(guards[0].test)=='x == y','Self-edge guard changed')
    require(ast.unparse(guards[1].test)=='self.dfs_tree.pred[y] == x','Tree fallback guard changed')
    require(len(guards[1].body)==1 and ast.unparse(guards[1].body[0])=='return fallback()','Tree fallback call changed')
    require(ast.unparse(fallback.body[0])=='self.fallback_ops += 1','Fallback increment changed')
    require(ast.unparse(fallback.body[1])=='cost = self.last_size','Fallback cost read changed')
    attempt=fallback.body[2]
    require(isinstance(attempt,ast.Try) and len(attempt.body)==1 and ast.unparse(attempt.body[0])=='self._rebuild()','Actual rebuild call changed')
    require(len(attempt.handlers)==1 and ast.unparse(attempt.handlers[0].type)=='ValueError','Catch type changed')
    require(len(attempt.handlers[0].body)==1 and ast.unparse(attempt.handlers[0].body[0])=='return reject()','Catch continuation changed')
    require(not attempt.orelse and not attempt.finalbody,'Unexpected catch suffix')
    branch_ast={'tree_guard':hashlib.sha256(ast.dump(guards[1],include_attributes=False).encode()).hexdigest(),'fallback':hashlib.sha256(ast.dump(fallback,include_attributes=False).encode()).hexdigest()}
    predecessors={};modules={}''')
s=s.replace("'schema_version':1,","'schema_version':1,'prepared_branch_ast_sha256':branch_ast,",1)
(f/'source_uf_tree_fallback_reject_binding.py').write_text(s)
Path('/tmp/tree-fallback-review.md').write_text('# Concrete tree-edge fallback rejection — R01 turn299\n\n'+closed+'\n\nDomain: '+domain+'\n\nAcceptance: source AST verifies self-edge precedence, literal tree-parent equality, fallback increment/cost/rebuild and single ValueError handler returning reject. Kernel relation binds chronological native reads, actual failed rebuild, conditional cleanup, full saved tuple helper and return/raise. Existing proofs derive snapshot observations and original counter increment; no output certificate is assumed.\n\nWhole D3 scope review: paper lines1165-1166 concern non-adopting insertion and non-tree deletion in dfs.py. UF adopting insertion followed by rejection is a distinct caller rollback assertion, originally refuted by the preserved witness. This theorem closes only the prepared tree-edge fallback rejection branch under explicit native original domains. FOREIGN, other exception paths, arbitrary legal histories/native domain derivation and physical representation equality remain open. General restoration flag stays false.\n\nResidual: '+residual+'\n')
s=Path('/tmp/validate-fallback-complete.py').read_text().replace('uf_fallback_complete_observations','uf_tree_fallback_reject').replace('UF_FALLBACK_COMPLETE_OBSERVATIONS_SOURCE_BINDING','UF_TREE_FALLBACK_REJECT_SOURCE_BINDING').replace('len(roots)==6','len(roots)==1').replace('PASS six','PASS one')
s=s.replace('/tmp/fallback-complete-review.md','/tmp/tree-fallback-review.md')
a=s.index("+[Path('/tmp')/n for n in [");b=s.index('\nfor path in paths:',a)
files=['create-tree-fallback-reject.py','prepare-tree-fallback-metadata.py','lnf-tree-fallback-register.py','lnf-tree-fallback-register.log','validate-tree-fallback.py','lnf-render-stream.py','lnf-tree-fallback-reject-1.log']
s=s[:a]+"+[Path('/tmp')/n for n in "+repr(files)+']\n'+s[b:]
Path('/tmp/validate-tree-fallback.py').write_text(s)
print('Prepared tree-edge fallback rejection metadata')
