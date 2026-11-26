import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal'); a=f/'witnesses/caller_hierarchy_deletion_caller_fields'
raw=Path('/tmp/lnf-hierarchy-caller-register.log').read_bytes()
assert b'Registered three complete non-tree caller field/graph roots' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_HIERARCHY_DELETION_CALLER_FIELDS_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():
    assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():
    assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
module='SourceCallerHierarchyDeletionCallerFields'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{module}.lean').read_text(),re.M)]
assert len(roots)==3 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:
    assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split()
    assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
assert 'Build: 1 compiled, 428 exact cache hits.' in (a/'lnf-hierarchy-caller-3.log.md').read_text()
review='''# Turn191 exact whole-D3 statement and domain review

The paper's D3 clause is: deleting a non-tree edge and inserting an edge that the jungle does not adopt leave the jungle and all timestamps unchanged (reducibleloopnestingforest.tex, D3). Non-adoption is the resulting jungle condition. Existing audited sourceOuter_literalCall_adopts and sourceInsertionLiteral_nonAdopting_allFields connect the actual literal insertion execution with that condition; it must not be replaced by only a syntactic comparison guard.

This batch proves three finite clauses: transport ordinary HierarchyMemory through an OwnedTreeFrame; derive joint caller, graph, tree and clock frames through either actual non-tree binder outcome; and compose the complete returned-true deletion caller, including actual paired graph removal, binder execution and cleanup. The final root derives current graph reads and exact removed-edge membership, transports the original represented hierarchy, preserves every tree attribute and every subscript of an originally owned tree/clock object. Surviving incidence forces the actual cleanup loop to skip. Thus the accepted non-tree caller field clause no longer requires SourceOuterMemory or a supplied AFTER state, AFTER reads or assumed cleanup outcome.

The exact domain remains fixed semantic vertices, ordinary BEFORE joint caller memory, graph domain and graph reads, the five address alignments, BEFORE hierarchy representation, a rooted Configuration with parent correspondence and edge inclusion, semantic non-tree deletion, and an actual returned-true caller execution. This conditional preservation theorem neither constructs every legal entry witness nor proves execution existence/totality or D1/D2 Configuration validity. Ordinary BEFORE hierarchy is meaningful semantic representation, not a desired AFTER premise; its production through all legal mixed histories is still a real gap. New graph contents are derived and are not assumed unchanged. An offline rebuilt Jungle cannot be substituted for the live caller Jungle.

Acceptance met for those three finite clauses under Lean 4.35.0-rc3: one changed module, 428 exact cache hits. Three attempt logs preserve the reserved-name/state-placeholder/import errors and their corrections. No whole ledger row is promoted. Existing source bindings, originals, counterexamples and completion gates remain intact; this is a logical owned-heap/source-semantics proof, not a native physical-memory proof.

Exact next lemma: sourceRedSeqNonTreeDeletionHistory_hierarchyFields. Induct on chronological actual non-tree deletion calls from one initial HierarchyMemory, transport it using the new complete caller frame, and carry the derived current graph reads and exact chronological removals. Per-step rooted Configurations and common semantic parent correspondence must remain explicit until their legal-history production is proved; deleting a non-tree edge changes the graph, so old full Configuration edge inclusion cannot be silently reused. Review the resulting domain before another layer. snapshot_binding remains next; full mixed-history entry production, D1/D2, accepted repair/caller correctness, totality, native physical/cost claims, sorted rebuild semantics, the prepared/unapplied UF correction and both-paper completion remain residual.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out: out.write('\n\n'+review)
for name in ['/tmp/lnf-hierarchy-caller-register.py','/tmp/create-hierarchy-caller-registration.py','/tmp/write-hierarchy-caller.py','/tmp/validate-hierarchy-caller.py']:
    shutil.copyfile(name,a/(Path(name).name+'.md'))
(a/'GENERATOR_CORRECTIONS.md').write_text('The retained original source generator predates final elaboration corrections. Final checked Lean source uses fieldFrames instead of reserved protected, specifies GraphCellRegistry deleted, and imports SourceDeletionPredecessorReads for graphInputReads_graphPayloadFrame. The versioned binding hashes the final checked source.\n')
print('Validated three roots, module/predecessor hashes, import/axiom registration, all log hashes and whole-D3 residual review; Goal active.')
