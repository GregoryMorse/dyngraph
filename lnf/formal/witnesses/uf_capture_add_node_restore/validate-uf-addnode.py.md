import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_capture_add_node_restore'
b=json.loads((f/'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
assert set(b['checked_predecessors_sha256'])=={'CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json','UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'}
prior=json.loads((f/'CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json').read_text())
for k in prior:
 if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceUfCaptureAddNodeRestore','SourceUfAddNodeOperationsRestore']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==3
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn220: UF capture, complete registration, operations and native forest/link restore

Previous turn was progress: two pinned Lean roots derived all17 current reads/native representation for general D3 histories and actual constructor/registration, with explicit whole-D3/snapshot domain review. This turn follows the separate snapshot-binding correction path.

Exact claim/finite gap: the prepared UF rejection correction must retain the captured forest copy and saved parent/rank rows while actual endpoint registration can change DFS, graph, loops, UF forest and work. sourceUfCapture_addNode_savedForest now derives protected original forest dictionary/order, saved list/rows and native saved memory through actual complete capture and complete SourceUfAddNodeRun. Current maintained storage, predecessor graph registry, lp forest read and all needed original owners come from the actual capture, its existing-object frame and native history. The predecessor registry is transported for every actual key/set, not assumed at the intermediate heap. Captured private forest-copy and saved-list/row owners are derived by existing capture lemmas; complete registration payload/private-array frames then protect their data. No protected AFTER input is used.

sourceUfCapture_addNode_restore_forest composes actual forest clear/update and actual native saved-value restore loop. Forest/source separation comes from capture allocation freshness. It proves exact original forest dictionary and native key order, and original parent/rank reads for every originally referenced forest item. Complete original dictionary enumeration finds the corresponding captured link; actual loop reads bind saved data. sourceUfCapture_addNode_operations_restore_forest also admits intervening actual UF find/union operations using existing dictionary/array frames. These operations may change item parent/rank; no unchanged probe heap is assumed.

Acceptance met for this finite source composition. Exact Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4: capture/complete-registration/restore target passed 1 compiled/304 exact cache hits, operations composition passed 1 compiled/305 exact cache hits. First compilation failed because a local name used Lean's reserved protected keyword; renamed savedFrame, no statement change. Both diagnostics/final logs/SHA retained. Three public roots/imports and versioned binding registered. Binding preserves all prior products and checks both current D3 and UF complete-registration frozen-source predecessors, including the prepared correction ancestor. Whole ledger statuses unchanged; no full audit or checker/resource change.

Exact domain and residual: ordinary BEFORE maintained DFS storage, predecessor registry, lp attributes, forest/item typing, original dictionary completeness and parent/type/self ownership outside snapshot payload roles. Existing default-mode SourceAddNodeDfsRun domain is retained. The result covers the forest/link restore subsequence, not the full helper/caller or external row aliases. Registration may add fresh nodes; this is an internal rejection-cleanup dependency, not widening the paper's fixed-vertex edge-update claim. Actual caller newly_added uses original memberships, deduplicates x==y via dict.fromkeys, then runs add_node in endpoint order; that guard/list binding remains to compose. Actual DFS/sweep/fallback rebuild, full helper ordering, candidate-edge/fresh-key graph cleanup and direct/fallback/exception control flow remain open. Original kernel UF rejection witness is reused; correction remains prepared/unapplied. D3 history representation is proved in its reviewed D3-preserving scope; arbitrary adopting/tree-deleting representation remains D1/D2. Physical/cost, totality, repair/caller correctness, sorted rebuild and both papers remain incomplete.

Exact next lemma/tactic: sourceUfCaller_registrationProbeSavedMemory. Bind prepared add_edge's list(dict.fromkeys(n for n in (x,y) if n not in self.succ)) and actual registration iteration. Case split original memberships/x==y, compose complete add_node capture/snapshot/saved-memory frames for each actual head, and use tail induction with source-derived storage/owners. Derive protected snapshot contents without desired AFTER premises, then compose actual DFS/sweep and complete helper order. Goal stays active; no automatic turn allowance applies.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
 with (f/name).open('a') as out:out.write('\n\n'+review)
for src,dest in [('/tmp/lnf-uf-addnode-register.log','REGISTRATION.log.md'),('/tmp/lnf-uf-capture-addnode-restore-1.log','FAILED_RESERVED_LOCAL.log.md')]:
 raw=Path(src).read_bytes();(a/dest).write_bytes(raw);(a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
for n in ['make-uf-capture-addnode-restore.py','make-uf-addnode-operations-restore.py','prepare-uf-addnode-register.py','extend-uf-addnode-register.py','attach-uf-binding.py','lnf-uf-addnode-register.py','validate-uf-addnode.py']:
 raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
# Preserve the exact post-diagnostic module as well as its initial generator.
raw=(f/'LNF/Reducible/SourceUfCaptureAddNodeRestore.lean').read_bytes()
(a/'CHECKED_CAPTURE_REGISTRATION_RESTORE.lean.md').write_bytes(raw)
(a/'CHECKED_CAPTURE_REGISTRATION_RESTORE.lean.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  CHECKED_CAPTURE_REGISTRATION_RESTORE.lean.md\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==2
print('Three roots, actual UF capture/registration/operations/forest-link restore, both frozen predecessors and evidence validated; whole scopes partial.')
