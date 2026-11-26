import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_registration_dfs_probe'
b=json.loads((f/'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
assert set(b['checked_predecessors_sha256'])=={'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json','UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'}
prior=json.loads((f/'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json').read_text())
for k in prior:
 if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceUfDfsLinkFrame','SourceUfRegistrationDfsProbe']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==2
assert len(b['prepared_registration_statements_ast_sha256'])==5
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
assert len(b['prepared_candidate_dfs_statements_ast_sha256'])==3
for m,h in b['reused_insertion_proof_sources_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
review='''# R01 turn223: actual candidate edge and incremental DFS protect complete UF saved inputs

Previous turn was progress: original forest/order and item parent/rank restored through selected endpoint registration and actual UF find/union operations. This turn closes the next named source-subsequence gap, sourceUfCaller_registrationDfsProbeSavedMemory, in the explicit existing DFS adapter entry domain.

Finite missing invariant: original native snapshot containers and UF outer tuple/link list/link rows must survive actual incremental DFS after registration and candidate graph insertion. Existing SnapshotPayloadRegion protects tokens7/30/31/32/33/34 but not UF capture roles90/91/92. Generic MaintainedBackendHistory/SourceMaintainedHistory may mutate private arrays, so its existence is insufficient. We preserve the original payload-region definition and all proofs/bindings. SourceUfDfsLinkFrame reuses the actual existing insertion statement/pending/body/run proof structure for the exact three additional capture roles. Private proof helpers derive each current receiver owner from reachable source memory; protect roles90/91/92 against allocation, private frame/window/visited/stack writes and native tree changes; and induct actual source suffix steps. This finite dependency is necessary for literal _restore_uf_insertion tuple unpack and saved-parent/rank iteration, not an unrelated physical layer. Original proof source hashes are recorded.

sourceCallerInsertionDfsRun_ufLinkFrame derives StoredRegionFrame for roles90/91/92 through complete actual insertion. It constructs joint/outer memory internally from ordinary current caller storage and the existing adapter's native BEFORE graph/all17 reads and Jungle/clock relation. It consumes no supplied AFTER frame or SourceOuterMemory.

sourceUfCaller_registrationDfsProbeSavedMemory composes actual complete capture, source-selected registration loop, SourceCallerEdgeRun.add in successor/predecessor order and actual incremental DFS. Current captured predecessor registry is derived by applying capture history to the predecessor-backed maintained representation. Registration loop old-owner preservation derives outer copy/list/row/tuple ownership. Candidate add uses existing non-set and snapshot frames and unchanged native owner map. Actual DFS supplies native and UF-link frames. The conclusion includes saved native memory, outer saved ownership, every captured native payload including optional level/DFS tuple and shallow maps, exact outer tuple/list/link rows, DFS tuple ownership and final caller graph storage. Capture tuple ownership is derived from actual snapshot return allocation plus existing maintained capture-tail lemmas. No intermediate saved-content or AFTER frame premise is used.

Exact source binding checks unchanged original and prepared UF hashes, the inherited capture/guard/registration subsequence and the next exact three statements: succ[x].add(y), pred[y].add(x), dfs.do_inc_add_edge_dfs(self.succ,self.dfs_tree,self.dfs_int,self.dfs_revint,x,y). This binds parameter order and source sequence; it is not yet a universal self-field/semantic-node address-layout theorem for the whole UF caller. Original products preserved.

Acceptance met for this finite conditional source composition. Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4: SourceUfDfsLinkFrame passed first focused check, 1 compiled/309 exact cache hits; SourceUfRegistrationDfsProbe passed first focused check, 1 compiled/310 exact cache hits. Two public roots/imports/versioned binding registered for trusted capture/controller audit; logs/SHA, generators/scripts and exact checked sources retained. No unchanged recheck or full model-turn audit, no guard/resource change, no whole ledger promotion.

Domain review and remaining clauses: initial ordinary maintained DFS/successor storage, predecessor registry, admissible parent/type/self roles, lp/forest ownership, original payload/item typing and actual selected registration. SourceCallerInsertionDfsRun explicitly retains BEFORE current Jungle/clock relation, graph reads and all17 native reads at the DFS entry after candidate insertion. These premises are part of the existing source adapter domain; this turn does not derive that UF-specific semantic entry domain from its original constructor/caller. This remains an exact named caller-domain gap, alongside complete UF self/operand/address layout. The result does not claim arbitrary malformed calls, totality, whole caller rollback, accepted repair correctness, whole item attribute equality or external alias restoration. Fixed-vertex paper edge-update scope remains unchanged; fresh registration remains an internal cleanup dependency. Prepared correction remains unapplied and original kernel rejection witness reused.

Exact next lemma/tactic: sourceUfDryRunExtend_savedInputs. Model the actual _dry_run_extend worklist pop/find/skip/FOREIGN/ESCAPE/body-add/predecessor-loop branches; induct actual iterations, composing existing UF find and fresh owned-set frames to protect derived native and UF outer inputs. Then fallback/full-sweep/rebuild probes, full helper ordering, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection paths. Separately derive the retained UF-specific DFS semantic entry and operand domain. D1/D2, repair/caller correctness, totality, physical/cost/aliases, sorted rebuild and both papers remain open. R01/D3/snapshot_binding partial; Goal active, manual pauses only.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
 with (f/name).open('a') as out:out.write('\n\n'+review)
raw=Path('/tmp/lnf-uf-registration-dfs-register.log').read_bytes();(a/'REGISTRATION.log.md').write_bytes(raw);(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
for n in ['make-uf-dfs-link-frame.py','make-uf-registration-dfs.py','prepare-uf-registration-dfs-register.py','lnf-uf-registration-dfs-register.py','uf-registration-dfs-ast-body.txt','prepare-validate-uf-registration-dfs.py','validate-uf-registration-dfs.py']:
 raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==2
print('Two roots, actual UF registration/paired add/DFS saved-input protection, frozen source sequence, exact adapter domain and evidence validated; whole scopes partial.')
