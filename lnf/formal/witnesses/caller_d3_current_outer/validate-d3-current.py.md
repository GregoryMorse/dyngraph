import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/caller_d3_current_outer'
b=json.loads((f/'CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
assert set(b['checked_predecessors_sha256'])=={'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json'}
prior=json.loads((f/'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json').read_text())
for k in prior:
 if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerD3CurrentOuterReads','SourceCallerD3ConstructedOuterReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==2
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn219: general current D3 reads and constructed caller; whole-domain review

Exact claim: sourceRetainedD3Calls_currentOuterReads derives final caller memory/domain, unchanged tree object, the original six-field native snapshot, current graph with exact chronological edge membership, and all17 SourceOuterReads plus native SourceOuterMemory at reconstructed row addresses. Its semantic tree/clock and environment are the original values. Ordinary BEFORE caller/graph/snapshot/all17 reads, mode/absence and address matching are inputs. SourceOuterMemory is derived internally. The actual history includes accepted non-adopting insertions, rejected insertions and retained non-tree deletions; actual produced parent guard defines non-adoption. No desired AFTER read, owner, snapshot or unchanged-heap premise is used. The graph may change and row addresses are reconstructed. General initially represented trees are permitted.

sourceRedSeqStateRegistration_d3Calls_currentOuterMemory supplies that theorem's initial representation from the actual root1 constructor, guarded registration and paired seed. It reuses seedClockReads, seedOuterMemory and levelTyped; proves final native tuple operands and environment evaluation from final caller memory; carries source, target, local addresses, label and clock bindings. This specialization is constructor-derived and does not establish that an arbitrary seeded graph's DFS tree is a valid Configuration/Jungle.

Acceptance: both changed targets passed on exact Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4, respectively 1 compiled/475 exact cache hits and 1 compiled/476 exact cache hits. Two public roots/imports and versioned frozen-source binding chain registered. Logs, SHA and generation/registration scripts retained for trusted capture/controller audit. No manual full audit, guard/resource change or unchanged rechecking.

Whole D3 statement/domain review: literal non-adopting insertion preservation is already proved for the actual produced-parent predicate, rather than merely an early guard; active source execution would adopt. Literal non-tree deletion preservation uses the actual parent guard and arbitrary normal suffix. Those results preserve represented jungle/tree fields and all interval/reverse fields under ordinary BEFORE native representation. Current representation is now derived for chronological D3-preserving histories, including general initial semantic trees, and for the actual constructor/registration specialization. Initial Jungle correspondence remains applicable because the same semantic tree and clock are retained. This is not arbitrary adopting insertion/tree-deletion history coverage. Availability after those mutating histories needs D1/D2 valid representation/repair, separately from D3's preservation claim. Whole ledger promotion awaits statement/domain review and immutable audit gates; no row advanced here.

Snapshot binding review: six-field DFS native helper contents, copying/row order/owner frames and the covered actual callers are proved in their stated domains. This does not rewind external aliases to probe-mutated inner rows or establish physical Python equality. Original UF rejection is kernel-refuted by the retained audited witness; the prepared general correction remains unapplied. Existing UF helper restoration results cover modeled UF operations, not arbitrary registration/DFS/sweep/fallback probes or complete direct/fallback/exception rejection paths. No finite replay is substituted for a universal proof.

Exact next finite lemma: sourceUfCapture_addNode_restore_forest. Compose actual capture, complete UF add_node saved-memory/outer-snapshot frames and existing link/forest restore lemmas to derive original forest/link/parent/rank restoration from BEFORE representation, with no protected AFTER premise. Keep broader DFS/sweep/rebuild probe and candidate graph/fresh-key cleanup as explicit residuals. D1/D2, repair/caller correctness, termination/totality, physical/cost, sorted rebuild and both papers remain open. R01/D3/snapshot_binding partial; Goal active/incomplete.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
 with (f/name).open('a') as out:out.write('\n\n'+review)
for src,dest in [('/tmp/lnf-d3-current-register.log','REGISTRATION.log.md')]:
 raw=Path(src).read_bytes();(a/dest).write_bytes(raw);(a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
for n in ['make-d3-current-outer.py','make-d3-constructed-outer.py','prepare-d3-current-register.py','lnf-d3-current-register.py','validate-d3-current.py']:
 raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==2
print('Two roots, general/constructed current all17 reads, frozen predecessor and evidence validated. Whole scopes partial; Goal active.')
