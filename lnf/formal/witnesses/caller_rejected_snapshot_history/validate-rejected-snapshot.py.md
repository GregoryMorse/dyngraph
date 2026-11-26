import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/caller_rejected_snapshot_history'
b=json.loads((f/'CALLER_REJECTED_SNAPSHOT_HISTORY_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_REJECTED_GRAPH_HISTORY_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceDfsSnapshotUnique','SourceCallerRejectedSnapshotHistory']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==5
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn214: identical native snapshot through chronological rejected calls

Exact finite claim: native snapshot views of the same heap and addresses determine the same entire DfsSnapshotPayload. That original payload survives every actual complete returned-false insertion in a finite chronological retained-endpoint rejection history. Actual constructor, guarded registrations and paired seed stages supply the initial payload, exact semantic vertex scope, native graph and row domains. Final child/interval rows have exactly the original virtual-or-registered domain and valid current references/arrays containing the original payload values.

snapshotLevelReads_unique separates the actual use_depth flag and compares the referenced dictionary, including its order. dfsSnapshotReads_payload_unique uses native dictionary/array injectivity and existing snapshot row functionality for children, parents, roots, optional level, intervals and reverse, including all dictionary orders. Neither takes desired AFTER premises. The single-call theorem identifies the native shared restoration witness with the caller-provided original payload using same-heap uniqueness. The history theorem threads current graph reads, memory/domain and that identical payload through the actual SourceRetainedRejectedCalls inductive trace. The constructor theorem derives exact final domains and row references directly from final native reads and the original registration invariant; row addresses may change.

Scope review against the whole paper D3: the paper states that non-tree deletion and non-adopting insertion preserve the jungle and timestamps. This batch closes a finite snapshot_binding dependency, not the whole D3 statement. Fixed semantic vertices, root1, exact injective Option-label coverage, paired seed graph, absent proposed pairs and endpoints root1 or incident in either direction to original edges are explicit. There are no unchanged AFTER reads, inverse-label certificates or SourceOuterMemory assumptions. Native graph enumeration and row addresses are allowed to change. The result is a general kernel theorem over such actual histories, not finite replay.

Residual: reconstruct all17 current live fields using current row/parent addresses and the original constructor payload shape; establish arbitrary accepted/mixed histories and seeded-graph Configuration validity. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, the prepared/unapplied UF correction and both papers remain open. Existing proofs and counterexamples are preserved; no whole ledger row promoted. Goal active.

Verification: both changed modules passed once under exact Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4, one compiled each with 447 and 466 exact cache hits respectively. Five roots/imports and versioned frozen-source binding registered for trusted immutable capture and controller full audit outside this turn. No guard/resource changes or manual full audit.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for src,dest in [('/tmp/lnf-rejected-snapshot-register.log','REGISTRATION.log.md')]:
    raw=Path(src).read_bytes();(a/dest).write_bytes(raw);(a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
for n in ['make-snapshot-unique.py','make-rejected-snapshot-history.py','prepare-rejected-snapshot-register.py','lnf-rejected-snapshot-register.py','validate-rejected-snapshot.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==2
print('Five roots, same-payload history and exact row domains, frozen-source chain and focused evidence validated; whole scopes remain partial.')
