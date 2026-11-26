import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/caller_retained_d3_history'
b=json.loads((f/'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
assert set(b['checked_predecessors_sha256'])=={'CALLER_MIXED_OUTER_SOURCE_BINDING.json'}
prior=json.loads((f/'CALLER_MIXED_OUTER_SOURCE_BINDING.json').read_text())
for k in prior:
 if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerAcceptedNonAdoptingSnapshot','SourceCallerRetainedD3History']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==6
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn218: accepted non-adopting caller and chronological D3 history

Previous turn classified as progress: two modules/three roots passed and registered actual mixed-history all17/Jungle derivation with an exact whole-scope review. This turn closes its next named finite gap.

Exact claim and acceptance: original native six-field DFS snapshot contents are preserved by a complete accepted non-adopting insertion, including actual endpoint registration, graph insertion, save/DFS/probe and independent LNF apply. Actual native final parent read != source is the non-adoption guard. No unchanged AFTER state, snapshot or read certificate is assumed. Existing endpoint keys force actual registration to skip; ordinary caller ownership/native BEFORE snapshot are inputs. Literal execution's represented BEFORE reads are already part of the source-bound DFS adapter, with SourceOuterMemory derived internally. Active execution would produce the adopted parent, so the actual final parent condition derives literal all-object preservation. SourceTreeParentRead_ownedTreeFrame proves parent-read equality from actual tree field ownership and the source frame, including the absent-pointer case. LNF probe's object frame and apply's tree/clock frames transport the result, without identifying their independent executions.

The new SourceRetainedD3Calls extends the previous restricted history with actual complete accepted insertion runs and their actual produced-parent guard. Each accepted step adds (source,target) to the chronological edge list; repeated pairs remain set-membership equivalent. Rejection preserves edges with absent-pair/retained-incidence guards; non-tree deletion filters the pair with surviving-incidence guards. A kernel induction derives final caller memory, graph domain, tree attribute object equality, original native snapshot and exact final graph membership. Its fromHierarchy theorem extracts the semantic child/parent payload invariant from ordinary initial hierarchy, and reconstructs current hierarchy at actual fresh native addresses. General initial represented trees are allowed; no constructor-star restriction or per-step AFTER snapshot/oracle is introduced. The original narrower history and all its prior proofs/bindings remain unchanged.

Verification: exact Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4. Accepted native snapshot target passed 1 compiled/472 exact cache hits; D3 history target passed 1 compiled/473 exact cache hits. The first accepted attempt needed case splitting a native key and simplifying list membership fully. The first history attempt referenced a private graph-frame helper; its existing proof was reused locally with no semantic change. Both failed diagnostics and final logs/SHA retained. Six new public roots/imports/versioned frozen-source binding registered for trusted capture/controller audit. No manual full audit or resource/checker change.

Whole-domain review: this extends legal-history coverage to accepted non-adopting updates, but does not cover arbitrary adopting insertions or tree deletions. Next sourceRetainedD3Calls_currentOuterReads composes the general history with existing dfsSnapshotReads_restoredOuterMemory_graph: derive initial native storage from ordinary BEFORE caller/graph/all17 reads, pass the derived final native snapshot/current graph/tree frame, reconstruct all17 final reads at fresh row addresses and preserve initial Jungle correspondence. Then review whole D3 availability. Whole R01/D3/snapshot_binding remain partial. D1/D2 valid Configuration/repair, caller verdict correctness, totality, physical/cost, sorted rebuild and prepared/unapplied UF correction remain separate open clauses. Both papers and Goal incomplete; Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
 with (f/name).open('a') as out:out.write('\n\n'+review)
for src,dest in [('/tmp/lnf-retained-d3-register.log','REGISTRATION.log.md'),('/tmp/lnf-accepted-nonadopting-1.log','FAILED_NATIVE_KEY_AND_MEMBERSHIP.log.md'),('/tmp/lnf-retained-d3-history-1.log','FAILED_PRIVATE_HELPER.log.md')]:
 raw=Path(src).read_bytes();(a/dest).write_bytes(raw);(a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
for n in ['make-accepted-nonadopting.py','fix-accepted-nonadopting.py','make-retained-d3-history.py','fix-retained-d3-history.py','prepare-retained-d3-register.py','lnf-retained-d3-register.py','validate-retained-d3.py']:
 raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==2
print('Six roots, actual accepted non-adopting preservation, chronological D3 induction, frozen-source predecessor and evidence validated. Whole scopes partial.')
