import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_registration_child_values'
raw=Path('/tmp/lnf-child-register.log').read_bytes()
assert b'Registered twelve native child-value and ordered semantic seed row roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_REGISTRATION_CHILD_VALUES_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_REGISTRATION_PARENT_ROOT_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerRegistrationChildValues','SourceCallerSeedChildReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==12 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for n in ['lnf-registration-child-values-1.log','lnf-seed-child-reads-1.log']:
    raw=(Path('/tmp')/n).read_bytes();assert b'Lean compilation failed' in raw
    (a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [v['exact_cache_hits'] for v in results['focused_builds']]==[446,447]
review='''# Turn201: actual child-value range and ordered semantic seed rows

Exact finite claim: sourceRedSeqStateRegistration_childValues derives six native snapshot reads, registration domains/frontier, current caller memory, graph coverage and root/membership facts, native parent consistency/unique child rows, parent-root shape, and SnapshotChildValues through the actual constructor and guarded registration loop. SnapshotChildValues means each native child-row member is an integer label belonging to the registered real-vertex list. Domain: live BEFORE storage, nonzero constructor root and processed labels, actual source runs including repeated registration attempts. Existing initialization, exact registration child-payload updates, actual guard-derived freshness, graph-prefix and LNF-suffix frames are reused. No initial/AF semantic child-encoding, desired reads/owners, SourceOuterMemory or whole-run correctness certificate is assumed.

The empty initial rows establish the range base. Actual fresh registration appends the integer node to the virtual-root row, creates an empty node row, and preserves other rows. snapshotDictionaryLists_data_unique proves observation functionality on the same heap/address, allowing the previously derived registration snapshot and exact source update to share the computed payload. Induction follows actual present/fresh source guard branches; the returned integer-domain equality is retained.

encodeNodes_of_valueRange decodes a list in its existing order, not by set equality or sorting. dfsRegistrationSnapshot_semanticChildren uses exact registered-key/semantic-label scope and actual native range to derive semantic ordered rows. It obtains semantic uniqueness from native Nodup and semantic child/parent consistency from native consistency and derived parent-root shape. sourceRedSeqStateRegistration_seedChildReads composes these on the SAME final heap with actual constructor, registration and paired seed graph-add stages, graph layout/exact edge reads, native snapshot, parent dictionary/subscript reads, root-nil/only-root and disabled-depth typing, and actual child/interval row addresses. Semantic branch fixes root1, injective Option-V labels, virtual label0/root label1 and exact coverage/scope. Child arrays equal encoded semantic lists by the conjunction of snapshot row equations and actual array observations. No presumed AFTER encoding is used. The graph-add stages are not full accepted DFS/LNF edge calls; no valid DFS Jungle for arbitrary seed edges is asserted.

## Whole-D3 statement/domain review before further layers

The paper's fixed-vertex edge-update D3 claim concerns non-adopting insertion and non-tree deletion leaving jungle/tree, intervals and reverse intervals unchanged. Existing literal guards/all-field transport and source adoption binding remain reusable. This batch closes a constructor-support gap, not that whole legal-history claim. For SourceOuterReads' exact 17 fields on this constructed/registered/paired-seeded state: childField/childCells come from six-field reads and row addresses; childValues now decode ordered lists; parentField/parentReads/parentTyped are composed from the prior native/semantic parent proof; consistent/unique now have the same child and parent semantics; rootNil/levelTyped are retained; intervalCells are derived but intervalValues still lack semantic pre/post binding; reverseTyped is native but reverseRead for every Nat still lacks semantic-clock correspondence; rootRead/only-root are derived; literal caller bindings exist separately and still require final shared layout/environment packaging. No whole all17 SourceOuterReads or SourceOuterMemory is claimed here. Legal-history transport remains incomplete through accepted mixed updates; actual non-tree deletion history and registration/snapshot restore results remain reusable. Offline rebuild is not assigned to the live DFS tuple. D1/D2, accepted repair/caller correctness, execution existence/totality, physical/cost, sorted rebuild, unapplied UF correction and full-paper gates remain distinct residuals.

Acceptance met for the finite native range and ordered semantic row/parent-consistency/uniqueness clauses. Twelve roots registered with imports/axiom enumeration and partial D3 ledger only. Both changed modules passed Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4 after concrete tactic fixes, one module each and 446/447 exact cache hits. Both initial failure logs are retained along with successful logs/SHA, source/predecessor hashes and inherited unchanged frozen AST guards. Original proofs, UF refutation, prepared/unapplied correction and resource guards remain. Trusted capture/controller audit occurs outside this turn; no full audit or whole-scope promotion requested.

Exact next lemma/tactic: sourceRedSeqStateRegistration_clockShape. Start with exact initial root interval/reverse payload; induct on actual fresh registration updates, using the frontier and already-proved clock data update. Derive native two-integer interval shape, valid nonnegative stamps and registered-label reverse range, then construct the same-state semantic clock and prove interval/reverse observations. Finish all17 layout/environment packaging and review accepted legal-history residuals before any further layer. Goal active/incomplete, reducible first.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-child-register.py','/tmp/validate-child-values.py','/tmp/make-child-register.py','/tmp/make-child-values.py','/tmp/make-semantic-children.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated twelve native child-value/semantic row roots; exact all17 residual review retained; whole claims partial; Goal active.')
