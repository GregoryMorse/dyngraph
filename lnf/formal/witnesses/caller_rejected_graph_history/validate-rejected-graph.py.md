import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/caller_rejected_graph_history'
b=json.loads((f/'CALLER_REJECTED_GRAPH_HISTORY_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_SEED_RETAINED_REJECTION_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerRejectedGraphInput','SourceCallerRejectedGraphHistory']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==4
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn213: post-rejection semantic graph and chronological history

Exact finite claim: full actual returned-false insertion with original absent pair and endpoint root-or-incidence restores current semantic graph reads. Those reads and the graph domain compose through any finite chronological sequence of such rejected calls. No statement of unchanged native set enumeration order or whole-heap identity is used.

sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads composes the existing full rejected caller native snapshot/dictionary/membership theorem with sourceRedSeqInsertionRun_graphDomain. It constructs BEFORE GraphSourceMemory from actual graph reads and registry ownership. Current integer rows come from the actual whole-caller graph domain and unchanged dictionary object reads. Existing graphSourceMemory_reordered reconstructs the current semantic row enumeration: integer candidates get original semantic preimages from restored membership. Hence every real semantic node has its original successors as a membership set, with actual AFTER graph reads. The same result retains the actual shared six native BEFORE/AFTER snapshot payload witness. All AFTER memory/domain/reads are derived from the actual run.

sourceCallerGraphInputReads_retainedRejected derives both native edge-absence tests, endpoint key presence and incident native cells from ordinary BEFORE semantic reads. The existing incidence bridge supports either graph direction; the edge-absence premise proves that the original incident edge survives rollback. Generic dictionary separation is a meaningful BEFORE layout requirement, not an AFTER certificate.

SourceRetainedRejectedCalls describes actual complete returned-false insertion calls, with semantic original-edge absence and endpoint root-or-incidence conditions. sourceRetainedRejectedCalls_semanticGraphInputReads inducts on this chronological source history, threading current memory, native paired/integer/closed/reciprocal graph domain and reconstructed semantic enumerations. Exact edge membership remains equal to the fixed original graph at each call; no assumed current graph equality, desired AFTER guard or inverse-label oracle is supplied.

sourceRedSeqStateRegistration_rejectedCalls_semanticGraphInputReads instantiates the induction using the actual root1 constructor, guarded registration and paired seed semantics. Native dictionary separation follows from constructor nonaliasing. Semantic labels and actual graph cell addresses are shared throughout. This graph-only constructor theorem supports broader native registration domains than the later exact-row-domain bridge; it does not claim exhaustive row-domain coverage without its separate scope hypothesis.

Whole scope review: paper D3 at reducibleloopnestingforest.tex:1165 means non-tree deletion and resulting non-adoption preserve the jungle/all timestamps. Previously proved literal/source and constructed all17 bridges remain preserved. This batch closes the graph-reading dependency needed to compose complete rejected callers; it does not prove arbitrary accepted or mixed caller histories, seeded-graph Configuration validity or full all17 induction. Six snapshots are shared natively for each call, but carrying the identical constructor payload witness through an entire history still needs dfsSnapshotReads_payload_unique from native read functionality, then sourceRetainedRejectedCalls_snapshotReads and exact row-domain composition. These are the next finite snapshot_binding clauses. D3/snapshot_binding remain partial; D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, prepared/unapplied UF correction and both papers remain open. Goal active.

Verification: pinned Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4. The generic graph theorem needed dictionaryTyped rather than dictionary as its GraphSourceMemory field. It compiled in the composed check; history needed an explicit import of the existing absent-edge theorem. Final focused history check passed with exact cache reuse of the generic theorem; failed logs are retained. Four roots/imports and versioned binding registered for trusted immutable capture/controller full audit outside this turn. No original source/proof/resource guard changed.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for src,dest in [('/tmp/lnf-rejected-graph-register.log','REGISTRATION.log.md'),('/tmp/lnf-rejected-graph-input-1.log','FAILED_FIELD_NAME.log.md'),('/tmp/lnf-rejected-graph-history-1.log','GENERIC_PASS_HISTORY_MISSING_IMPORT.log.md')]:
    raw=Path(src).read_bytes();(a/dest).write_bytes(raw);(a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
for n in ['make-rejected-graph-input.py','fix-rejected-graph-input.py','make-rejected-graph-history.py','fix-rejected-graph-history.py','prepare-rejected-graph-register.py','lnf-rejected-graph-register.py','validate-rejected-graph.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==1
print('Four roots, chronological graph scope, frozen-source chain and focused evidence validated; whole scopes remain partial.')
