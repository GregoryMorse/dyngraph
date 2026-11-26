import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_non_tree_deletion_history'
raw=Path('/tmp/lnf-nontree-history-register.log').read_bytes()
assert b'Registered two chronological non-tree deletion roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_NON_TREE_DELETION_HISTORY_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():
    assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():
    assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
module='SourceCallerNonTreeDeletionHistory'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{module}.lean').read_text(),re.M)]
assert len(roots)==2 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:
    assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
failed=a/'REGISTRATION_FAILED_1.log.md'
assert b'MemoryError' in failed.read_bytes()
(a/'REGISTRATION_FAILED_1.log.md.sha256.md').write_text(hashlib.sha256(failed.read_bytes()).hexdigest()+'  REGISTRATION_FAILED_1.log.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split()
    assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
assert 'Build: 1 compiled, 429 exact cache hits.' in (a/'lnf-nontree-history-2.log.md').read_text()
review='''# Turn192 chronological non-tree deletion statement/domain review

Exact claim: sourceRedSeqNonTreeDeletionHistory_hierarchyFields and sourceRedSeqNonTreeDeletionHistory_allFields cover arbitrary finite chronological actual returned-true non-tree deletion histories. The inductive domain contains only each actual caller run, its semantic non-tree condition against the fixed represented tree, and chronological composition. One initial hierarchy, graph-read representation and rooted Configuration suffice; there is no per-step hierarchy, Configuration, graph read or desired AFTER premise.

The actual head-call theorem derives current joint memory/hierarchy, graph reads, skipped cleanup and tree/clock frames. sourceNonTreeDeletionConfiguration constructs the next Configuration with edge relation (a != source or b != target) and old edge, the SAME jungle, tree-edge inclusion and DFS validity inherited through graph restriction. Thus it does not reuse the old Configuration's full edge-inclusion hypothesis after deletion. Recursion derives final graph reads, a SourceSemanticCompleteCallsTrace, exact membership iff initial membership and absence from the deletion list, unchanged hierarchy, every tree attribute and every originally owned tree/clock subscript. These are general kernel proofs, not finite replay.

Acceptance met for this deletion-only represented-entry scope. The initial Configuration edge relation need only be included in the represented graph: this supplies spanning incidence for cleanup, but is not itself a proof that all extra represented graph edges satisfy Configuration DFS validity. No such full actual-graph validity claim is made. Initial exact graph/Configuration equality, when needed for that claim, still needs its own binding. There is no assumption that AFTER graph values are unchanged.

Whole D3 still has two paper clauses: non-tree deletion and insertion not adopted by the resulting jungle. Existing audited sourceOuter_literalCall_adopts/sourceInsertionLiteral_nonAdopting_allFields already bind the literal insertion condition under SourceOuterMemory; they are reused, not reduced to an early guard. This batch closes chronological deletion entry propagation from one represented entry, not arbitrary mixed insertion/repair history production or the whole D3 row. The live caller cannot be replaced by an offline rebuilt Jungle.

Focused Lean4.35.0-rc3 passed with one compiled module/429 exact cache hits after replacing an unavailable propositional lemma with a direct proof; both logs and hashes are retained. Ledger registration initially exceeded the unchanged 256 MiB helper address-space cap while materializing JSON; streaming json.dump avoids that allocation without raising the limit, and the failed log is preserved. Versioned frozen source/AST/predecessor guards are preserved. No whole ledger status advances. Trusted Stop captures WIP; controller full audit remains outside this turn.

Exact next lemma/tactic: sourceRedSeqNonTreeDeletionHistory_snapshotData. Derive ordinary six-field DfsSnapshotReads preservation through these tree/clock frames, getting required field/dictionary/row owners from initial caller storage, then compose actual next snapshot capture. Do not assume protected saved contents or AFTER reads. Remaining: initial hierarchy/all17 reads through all legal mixed histories, whole snapshot_binding and D3, D1/D2/accepted repair/caller correctness, totality, native physical/cost claims, sorted rebuild semantics, prepared/unapplied UF correction and both papers. Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-nontree-history-register.py','/tmp/validate-nontree-history.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated two chronological roots, module/predecessor hashes, root/import/axiom registrations, all retained log hashes and exact remaining scope; Goal active.')
