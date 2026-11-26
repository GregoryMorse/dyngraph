import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_reject_cleanup';modules=['SourceUfRejectGraphCleanup','SourceUfRejectCallerInputs']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)];assert len(roots)==5
b=json.loads((f/'UF_REJECT_CLEANUP_SOURCE_BINDING.json').read_text())
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots'];assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for m in modules:
 assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
 assert b['lean_modules_sha256'][m]==hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()
review='''# R01 turn237: actual UF reject cleanup saved-input protection

Exact claim: Five roots prove native frames, maintained storage and all seven saved-input clauses through the literal ordered, independent conditional candidate discards. The actual caller root composes capture, registration, paired edge addition, actual incremental DFS, selected dry call, and graph cleanup. Restoration is after this cleanup and remains the immediate composition gap.

Exact domain: Prepared unapplied correction; fixed-vertex paper scope with empty newly_added deletion loop; finite normal native runs. Recorded had_succ/had_pred booleans independently parameterize skip and discard. Their chronological membership bindings and the derivation that newly_added is empty in this scope remain open. The caller retains original maintained graph/DFS storage, loop/self roles and exclusions, original lp attributes distinct from self, forest role72, original payload/item typing, and actual native prefix/dry/cleanup runs. No AFTER graph registry, desired reads, unchanged probe/heap, protected-content oracle or SourceOuterMemory premise.

SourceUfRejectDiscardRun skips only for a true recorded guard; for false it performs the actual dictionary subscript and native set.discard. SourceUfRejectGraphCleanupRun composes successor then predecessor, preserving their separate booleans. The omitted newly_added loop has zero iterations in the stated fixed-vertex domain. This does not yet prove which guard values the earlier caller computed. It permits both membership cases; no unconditional pair of discards or equality of guard flags is assumed.

The first proof derives owner equality and NonSetHeapFrame from actual set primitives. The storage root derives CallerGraphStorage and SnapshotPayloadFrame from original storage, handling dictionary/row aliases by the existing native graph-mutation lemmas. The seven-clause saved-input root then transports DFS saved memory, outer saved memory, full native payload contents, DFS tuple ownership, outer tuple contents, link-list contents, and every parent/rank link tuple. Graph set values may change; no unchanged-after-state premise or result is asserted.

The stronger nativeSavedInputs root removes even current graph-storage premises. Native saved dictionaries/arrays cannot be changed by a set primitive. Registry transport derives dictionary subscript reads against the original typed dictionary and retains actual array-cell owners and contents. Optional saved level contents are transported by native dictionary typing. The actual caller root first reuses audited sourceUfCaller_registrationDfsDryCall_savedInputs and then applies this stronger theorem to the real cleanup run. Thus no graph registry after arbitrary dry-run mutations is supplied as a certificate. Actual cleanup heaps and owners are used throughout.

Acceptance met: all seven saved-input clauses survive the actual fixed-vertex cleanup prefix in source order, and follow from the actual original capture/caller/dry history. This is not complete rejection rollback. The full helper must still be composed AFTER cleanup; the previous helper theorem starts directly at dryAfter and cannot be applied by pretending cleanup is read-only. Rejected counter updates and False/ValueError outcomes also remain unproved here.

Next exact lemma: sourceUfDryReject_restoreHelper_observations. Factor the normal-helper proof over the actual cleanup prefix, transporting original receiver and row domains through the native non-set frame and using the derived saved inputs. Do not synthesize an unchanged dry-call state. Then bind recorded guards and fixed-vertex scope to earlier membership/newly_added computation. Forest coverage, chronological DSU role71/entry, Jungle/graph/read/self/operand/semantic-node layout, fallback/rebuild/all rejection branches, D1/D2, repair/caller, totality and physical/cost remain open. R01, D3, snapshot_binding and both papers remain incomplete. Witness/prior proofs preserved; correction prepared/unapplied.

Both changed targets passed on the first focused check under exact Lean4.35.0-rc3, one compiled module each, with 341 and 342 exact cache hits. Sources, generators and passing logs/SHA retained. The new versioned binding inherits all prior original/prepared source hashes and checks the exact complete reject() AST, including restore after graph cleanup and the unproved counter/return/raise suffix. AST equality does not prove those suffix semantics. No source correction applied, checker/resource change, manual full audit or unchanged Lean recheck. Whole ledger statuses remain partial. Stop capture and full controller audit are external; native Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-reject-cleanup.py','make-uf-reject-caller.py','prepare-uf-reject-register.py','lnf-uf-reject-register.py','lnf-uf-reject-register.log','validate-uf-reject.py']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(r['focused_builds'])==2 and all(x['compiled']==1 for x in r['focused_builds'])
print('Validated five UF reject cleanup/caller roots, inherited exact source binding and checked-source evidence; whole scopes partial.')
