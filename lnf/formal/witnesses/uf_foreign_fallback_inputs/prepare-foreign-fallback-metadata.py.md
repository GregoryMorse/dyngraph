from pathlib import Path
import ast,re
f=Path('lnf/formal');modules=['SourceUfForeignFallbackInputs','SourceUfForeignFallbackCounter']
closed='sourceUfDryCall_graphRegistry derives graph dictionary/row registry and dictionary equality through every actual dry-call outcome. sourceUfForeignFallbackReject_savedInputs derives saved native memory, outer owners, payload/tuple/list/link contents from original capture/registration/insertion/DFS through actual FOREIGN dry call, fallback increment/cost, failed rebuild and conditional cleanup. sourceUfForeignFallbackReject_originalCounterAndCompletion derives final original rejected_ops+1 and logical completion through that dry call, failed fallback, cleanup, full helper and reject tail.'
domain='Fixed registered-vertex edge-update scope. Saved-input root uses original native maintained-backend/both graph registries, parent/type/caller ownership and exclusions, native loop-parent type/distinctness, forest ownership, payload reads/typed items, actual capture/registration/paired insertion/DFS/FOREIGN dry call/fallback/cleanup. Counter root uses original native backend/graphs, caller owner/non-frame token, counter read, native endpoint rows, actual fixed-vertex preamble and chronological runs. Generic graph root allows every dry-call outcome with only native BEFORE graph registry. No desired AFTER reads, owners, memory, contents or frames, SourceOuterMemory or unchanged-state premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfForeignFallbackReject_restoreHelper_observations: bind original helper receivers and saved rows through actual FOREIGN dry call plus failed fallback, then compose full original graph/backend snapshot observations and concrete FOREIGN catch dispatch. Current saved-input root stops before the full helper; counter root proves only counter/completion. Native legal caller histories/BEFORE-domain derivations, other failures, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers remain open. Recursive gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
s=Path('/tmp/lnf-tree-fallback-register.py').read_text().replace('turn299','turn300')
s=s.replace("a=f/'witnesses/uf_tree_fallback_reject'","a=f/'witnesses/uf_foreign_fallback_inputs'")
s=s.replace('witnesses/uf_fallback_complete_observations/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_tree_fallback_reject/CONTROLLER_AUDIT_BOUNDARY.json')
for name,value in [('modules',modules),('closed',closed),('domain',domain),('residual',residual)]:
 pattern=r'modules=\[[^\n]+\]' if name=='modules' else r'^'+name+r'=[^\n]+'
 s=re.sub(pattern,lambda m:name+'='+repr(value),s,count=1,flags=re.M)
s=s.replace('len(roots)==1','len(roots)==3').replace("'registered_new_roots':1","'registered_new_roots':3").replace("['lnf-tree-fallback-reject-1.log']","['lnf-foreign-fallback-inputs-2.log']")
s=re.sub(r"'notes':'[^']*'",lambda m:"'notes':"+repr('Two changed modules and three general roots passed pinned Lean4.35.0-rc3. Initial saved-row tuple projection failed, corrected without changing theorem domain or guards; failed log retained. Source/cache reuse preserved. Saved helper inputs and original counter/completion through FOREIGN fallback; complete snapshot/dispatch binding remains open.'),s,count=1)
a=s.index("review='R01");b=s.index("\nrow['remaining']",a)
s=s[:a]+"review='R01 turn300 FOREIGN dry-call/fallback saved inputs and original counter: '+closed+' Exact domain: '+domain+' Acceptance: derive cleanup-exit saved helper inputs and original counter/completion from actual chronological runs without intermediate output certificates. Three focused-pass roots; whole scopes partial. Residual: '+residual"+s[b:]
s=s.replace('concrete tree-edge fallback dispatch/catch','FOREIGN dry-call/fallback saved inputs and original counter')
s=s.replace('Bind FOREIGN dry-run fallback after protecting captured state and native domains across the actual call','Bind original helper receivers/rows and complete graph/backend observations through FOREIGN dry-call/fallback, then concrete catch dispatch')
s=s.replace("'next_lemma':'sourceUfForeignFallbackReject_savedInputs'","'next_lemma':'sourceUfForeignFallbackReject_restoreHelper_observations'")
a=s.index("progress='# Current proof state");b=s.index('\nassert len(progress.split())',a)
p='''# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn300; reducible first; manual pauses only. Previous turn: verified progress. Correction prepared/unapplied; original witness preserved.

Closed: sourceUfDryCall_graphRegistry protects native graph dictionary/row registry and dictionary equality through every actual dry-call outcome. sourceUfForeignFallbackReject_savedInputs derives all saved helper memory/owners/payload/tuple/list/link contents from original capture/registration/insertion/DFS through actual FOREIGN dry call, fallback increment/cost, failing rebuild and conditional cleanup. sourceUfForeignFallbackReject_originalCounterAndCompletion transports original rejected_ops through that actual dry call and derives final original+1 and logical completion through failed fallback, cleanup, full helper and reject tail.

Exact domain: fixed registered vertices; original native backend/both graph registries, payload/typed-item reads, auxiliary/caller ownership/exclusions, loop-parent native type/distinctness and forest ownership; actual chronological source runs. Counter root separately uses native endpoint rows, actual fixed-vertex preamble, original counter read and non-frame token. Generic graph root takes native BEFORE graph registry. No desired AFTER reads/owners/memory/frames/contents, SourceOuterMemory or unchanged-state premise.

Acceptance met: three general roots in two changed modules passed pinned Lean4.35.0-rc3, using exact cache. Initial invalid projection failed; corrected log/evidence retained. Finite source/AST binding: witnesses/uf_foreign_fallback_inputs. Whole statuses partial; recursive source gate pending preserved256MiB failure.

AUDITBOUNDARY

Next exact lemma/tactic: sourceUfForeignFallbackReject_restoreHelper_observations — transport original receiver/row/type frames through actual dry-call allocation/loop, reuse failed-rebuild and actual full-helper lemmas with newly derived saved inputs, then compose original graph/backend snapshot observations and concrete FOREIGN catch dispatch.

Residual: saved-input theorem stops at cleanup, counter theorem closes counter/completion only; FOREIGN full snapshot/dispatch remains open. Native legal caller histories/BEFORE-domain derivations; DSU semantics, D1/D2 repair/caller, other failures, totality/physical/library/cost and both papers. D3 early guards remain separate from UF adopting-insertion rejection; general_restoration_proved=false.
'''
s=s[:a]+'progress='+repr(p).replace('AUDITBOUNDARY',"Controller boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.")+'\n'+s[b:]
s=s.replace('Registered one successfully compiled Lean root','Registered three successfully compiled Lean roots')
Path('/tmp/lnf-foreign-fallback-register.py').write_text(s)
s=(f/'source_uf_tree_fallback_reject_binding.py').read_text()
s=re.sub(r'^MODULES=.*',lambda m:'MODULES='+repr(modules),s,count=1,flags=re.M)
s=s.replace("['UF_FALLBACK_COMPLETE_OBSERVATIONS_SOURCE_BINDING.json']","['UF_TREE_FALLBACK_REJECT_SOURCE_BINDING.json']").replace('len(roots)==1','len(roots)==3')
s=s.replace("path=FORMAL/'UF_TREE_FALLBACK_REJECT_SOURCE_BINDING.json'","path=FORMAL/'UF_FOREIGN_FALLBACK_INPUTS_SOURCE_BINDING.json'")
tree=ast.parse(s);replacements=[];lines=s.splitlines(keepends=True)
for node in ast.walk(tree):
 if isinstance(node,ast.Dict):
  for key,value in zip(node.keys,node.values):
   if isinstance(key,ast.Constant) and isinstance(value,ast.Constant) and key.value in ['scope','before_domain','native_boundary','residual']:
    text={'scope':closed,'before_domain':domain,'native_boundary':'Actual FOREIGN dry-call followed by fallback increment/failure/cleanup; saved helper inputs and original counter/completion, not full restored snapshot or catch dispatch.','residual':residual}[key.value]
    start=sum(map(len,lines[:value.lineno-1]))+value.col_offset;end=sum(map(len,lines[:value.end_lineno-1]))+value.end_col_offset;replacements.append((start,end,repr(text)))
for a,b,text in sorted(replacements,reverse=True):s=s[:a]+text+s[b:]
s=s.replace('Finite tree-edge fallback rejection binding passed','Finite FOREIGN fallback inputs binding passed')
s=s.replace('    predecessors={};modules={}', '''    foreign=next(n for n in insertion.body if isinstance(n,ast.If) and ast.unparse(n.test)=="verdict == 'FOREIGN'")
    require(len(foreign.body)==1 and ast.unparse(foreign.body[0])=='return fallback()','FOREIGN fallback call changed')
    dry=next(n for n in insertion.body if isinstance(n,ast.Assign) and isinstance(n.value,ast.Call) and ast.unparse(n.value.func)=='self._dry_run_extend')
    require(ast.unparse(dry)=='verdict, body = self._dry_run_extend(head, {x})','Actual dry-run argument/unpack changed')
    escape=next(n for n in insertion.body if isinstance(n,ast.If) and ast.unparse(n.test)=="verdict == 'ESCAPE'")
    require(ast.unparse(escape.body[0])=='return reject()' and insertion.body.index(dry)<insertion.body.index(escape)<insertion.body.index(foreign),'Verdict dispatch order changed')
    branch_ast['foreign_guard']=hashlib.sha256(ast.dump(foreign,include_attributes=False).encode()).hexdigest()
    branch_ast['dry_call']=hashlib.sha256(ast.dump(dry,include_attributes=False).encode()).hexdigest()
    predecessors={};modules={}''',1)
(f/'source_uf_foreign_fallback_inputs_binding.py').write_text(s)
Path('/tmp/foreign-fallback-review.md').write_text('# FOREIGN dry-call/fallback native saved inputs and original counter — R01 turn300\n\n'+closed+'\n\nDomain: '+domain+'\n\nAcceptance: original caller storage/owners are derived through capture/registration/paired insertion/DFS; existing actual dry-call live/tree/owner, dictionary/set and saved-input frames establish fallback entry. Native increment frames establish failed-rebuild entry; general failed-rebuild saved-input and cleanup lemmas give helper preconditions. Independently original counter is framed across the dry call and composed through fallback/helper/return. These are universal kernel results, not finite replay.\n\nScope review: no complete FOREIGN snapshot or dispatch theorem yet. The saved-input root has no full helper premise/conclusion. Counter root does execute helper but only concludes counter/completion. Graph enumeration order, arbitrary physical equality and other failure/totality cases are not claimed. Whole D3 early guards remain distinct from UF rejection.\n\nResidual: '+residual+'\n')
s=Path('/tmp/validate-tree-fallback.py').read_text().replace('uf_tree_fallback_reject','uf_foreign_fallback_inputs').replace('UF_TREE_FALLBACK_REJECT_SOURCE_BINDING','UF_FOREIGN_FALLBACK_INPUTS_SOURCE_BINDING').replace('len(roots)==1','len(roots)==3').replace('PASS one','PASS three')
s=s.replace('/tmp/tree-fallback-review.md','/tmp/foreign-fallback-review.md')
a=s.index("+[Path('/tmp')/n for n in [");b=s.index('\nfor path in paths:',a)
files=['create-foreign-fallback-inputs.py','prepare-foreign-fallback-metadata.py','lnf-foreign-fallback-register.py','lnf-foreign-fallback-register.log','validate-foreign-fallback.py','lnf-render-stream.py','lnf-foreign-fallback-inputs-1.log','lnf-foreign-fallback-inputs-2.log']
s=s[:a]+"+[Path('/tmp')/n for n in "+repr(files)+']\n'+s[b:]
Path('/tmp/validate-foreign-fallback.py').write_text(s)
print('Prepared FOREIGN fallback inputs/counter metadata')
