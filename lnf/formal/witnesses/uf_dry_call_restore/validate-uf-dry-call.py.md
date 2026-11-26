import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil
f=Path('lnf/formal');a=f/'witnesses/uf_dry_call_restore'
modules=['SourceUfDryRunRestore','SourceUfDryCall']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==4
binding=json.loads((f/'UF_DRY_CALL_RESTORE_SOURCE_BINDING.json').read_text())
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for r in roots:
 assert r in row['proof_roots']
 assert '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:
 assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
review='''# R01 turn225 source and statement review

Four universal kernel roots close two finite clauses in the prepared, unapplied UF correction. The unchanged original and its audited rejection counterexample remain preserved. Fixed-vertex edge-update paper scope is retained; registration is an internal correction cleanup dependency, not an expansion of the paper domain.

sourceUfDryRunExtend_restore_forest composes the already checked actual capture, selected endpoint registration, paired candidate edge add, incremental DFS and finite dry-run with actual forest dictionary clear/update and saved-value restoration. Original BEFORE forest order covers all original items. Capture-derived links and preserved saved copies establish equality of the restored forest heap/order and every original item's parent/rank. Changed intermediate parent/rank values are allowed; no unchanged AFTER premise is supplied.

SourceUfDryCall adds the actual read-only insert_edge branches reaching the dry-run: x differs from y; current tree parent is not x; either the current back-edge guard chooses y, or a nonzero established REDUCIBLE header passes ancestor and cross-edge guards. Native get defaults and back-cross OR forward-cross short-circuit helpers match the frozen Python. The actual {x} argument is allocated before the callee body/work sets. Other dispatch branches are outside this relation, and their correctness is not inferred.

sourceUfDryCall_savedInputs derives native/outer saved contents and ownership through actual singleton allocation and all represented finite normal dry-run outcomes. sourceUfCaller_registrationDfsDryCall_savedInputs discharges these intermediate entry requirements with the actual original prefix. sourceUfDryCall_restore_forest then recovers the complete original forest/order and every original parent/rank through the actual clear/update and saved-link loop subphase. This is not yet the whole restore helper: its preceding old-row writes, lp field receiver binding, following outer loop metadata writes and all interleaves require composition in source order.

The versioned binding executes and preserves the preceding UF_DRY_RUN_EXTEND product and inherited source checks. It separately freezes the exact insert_edge dispatch and singleton-call AST, entire prepared restore-helper AST and three DFS cross-edge helper ASTs. These are literal bindings to unchanged frozen files, not a finite replay proof. Kernel statements quantify over finite actual source histories in the explicit logical native domain.

No desired AFTER, saved-protection oracle or SourceOuterMemory premise is accepted. Ordinary original BEFORE storage/payload/item assumptions and complete original forest order remain explicit. The existing incremental DFS adapter still requires entry Jungle/clock, graph and all17 native read domain; deriving this for the UF constructor/caller plus complete self/operand/semantic-node address layout remains open. Normal execution relations do not establish exceptions, totality, physical Python allocation/ABI/GC, external aliases or costs.

Acceptance met: source-selected dry-call saved inputs and restoration of every original forest binding/order/item parent/rank through the forest/link restore subphase. Two meaningful changed targets passed their first focused checks on Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4: one compiled/312 cached, then one compiled/313 cached. Exact checked sources, generators, registration script, focused logs and SHA retained. Controller-owned immutable capture/audit pending; no manual full audit and no whole ledger row promotion.

Next lemma: sourceUfDryCall_restorePrefix_savedInputs. Extract actual prefix scalar writes and use existing owner, array/dictionary-frame and saved-memory lemmas to transport the newly derived saved inputs through outer/inner unpack and three original-reference assignments, then derive actual receiver bindings. Next compose native old rows, interleaves and whole restore-helper order; fallback/full-sweep/rebuild probes, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection remain. D1/D2, repair/caller correctness, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Goal active; manual pauses only.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for n in ['make-uf-dry-restore.py','make-uf-dry-call.py','prepare-uf-dry-call-register.py','lnf-uf-dry-call-register.py','validate-uf-dry-call.py']:
 raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
raw=Path('/tmp/lnf-uf-dry-call-register.log').read_bytes();(a/'REGISTRATION.log.md').write_bytes(raw);(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(r['compiled'],r['exact_cache_hits']) for r in results['focused_builds']]==[(1,312),(1,313)]
assert len((f/'PROGRESS.md').read_text().split())<400
print('Validated four roots, literal source binding, two focused passes and exact source/log evidence; whole scopes partial.')
