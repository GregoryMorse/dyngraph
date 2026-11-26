import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_dry_run_extend'
b=json.loads((f/'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
assert set(b['checked_predecessors_sha256'])=={'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json','UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'}
prior=json.loads((f/'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json').read_text())
for k in prior:
 if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceUfDryRunExtend']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==5
assert len(b['prepared_dry_run_ast_sha256'])==64
assert b['whole_D3_closed'] is False and b['whole_snapshot_binding_closed'] is False
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn224: saved inputs survive actual UF dry-run

Previous turn classification: verified progress. Two roots closed actual UF registration, paired edge insertion and incremental DFS saved-input preservation. Current finite gap: `_dry_run_extend` calls `lp.find`, whose path compression can mutate old parent links, despite the source comment “Read-only”. Native set and find semantics must preserve the saved restore inputs without assuming an unchanged after-state.

Exact scope: prepared/unapplied UF correction only; original source, original kernel rejection counterexample, previous bindings/proofs and original checker/resource limits are preserved. Ordinary logical plain-integer native heaps, arbitrary finite normal dry-run histories; no successful outcome or termination premise. The outer caller theorem starts with the same original BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership, original payload/item typing and actual capture/selected registration/paired add/DFS as the previous root. Dry-run head and seed-set arguments are explicit; exact insert_edge dispatch/operand binding remains a named gap. Fixed-vertex edge-update paper scope is retained.

SourceUfDryRunExtend defines all actual statement/branch relations. It allocates the empty body and copies the actual seeds into a fresh work set using existing native source semantics; loops over actual positive work-set length and pop of any present element; reads self.lp and executes actual SourceOfflineDsuFindRun; preserves short-circuit head equality/body membership; reads the current looptype dictionary with native NONHEADER default0 and compares REDUCIBLE1; then reads current dfs_int and the existing actual ancestor helper. FOREIGN and ESCAPE retain any parent compression that already occurred. The success branch adds rv to body, reads self.pred[rv], enumerates that native integer set, and inducts the exact self-edge/back-edge skip or work.add branch with current self.dfs_tree/dfs_int bindings. The empty-work exit is OK. Outcome plus internal allocated body is the decoded logical result: Python returns body only for OK, and None for FOREIGN/ESCAPE. No claim about physical tuple allocation, native pop selection order, or interpreter exceptions is added.

A private effect history is extracted from those exact actual source runs. It contains only allocations, native set methods and actual UF find, never a supplied frame. Existing find dictionary/array lemmas allow compression; native set non-set frames and allocation freshness compose by induction. For existing dictionaries/arrays, owner equality follows from allocation freshness at the typed address, unchanged set owner maps, and actual compression attribute-write owner preservation. This derives both heap and owner frames without requiring universal StorageLive or an AFTER certificate.

Five public roots: sourceUfDryRunExtend_dictionaryFrame and sourceUfDryRunExtend_arrayFrame; sourceUfDryRunExtend_payloadContents transports six-field/nested/optional-level snapshot data, DFS tuple, shallow old-row maps and forest/parent/type/count copies; sourceUfDryRunExtend_savedInputs derives saved memory and array registries, complete outer ownership, native contents, DFS-tuple owner and exact tuple/list/link-row data from ordinary BEFORE dry-run saved data. Those intermediate BEFORE data are discharged in sourceUfCaller_registrationDfsDryRun_savedInputs by composing the previously checked complete original capture/registration/candidate/DFS prefix. The composed theorem accepts no saved-content, frame or SourceOuterMemory AFTER premise.

The source binding preserves and executes both preceding versioned products and all inherited literal bindings. It checks unchanged original/prepared source hashes, the exact complete _dry_run_extend AST against a literal template, the full unchanged lnf_common source hash and NONHEADER/REDUCIBLE constant tuple, plus inherited capture/registration/candidate-DFS sequence, frozen DFS helper/source and caller guards. Matching finite replay is not claimed as a universal proof; universal finite-history preservation is the kernel theorem.

Acceptance: every original saved native/outer content and required saved ownership survives all represented finite normal dry-run outcomes after the actual prefix. Focused Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4 passed: one compiled module, 311 exact cache hits. First attempt failed on two syntax issues (pipeline precedence and reserved binder prefix); final check also includes ownership/registry strengthening. Both logs and exact final sources/scripts/SHA retained. Five roots registered for trusted immutable capture/controller audit, no manual full audit and no whole ledger advancement.

Retained domain: SourceCallerInsertionDfsRun still carries BEFORE current Jungle/clock, graph reads and all17 native reads at DFS entry after candidate insertion. Deriving those UF-specific semantics from its constructor/caller and complete self/operand/address layout remains open. Current dry-run modeling binds the helper's actual statements; it does not yet bind the complete insert_edge dispatch, head/seeds selection, callback capture or return unpack. No rejection rollback, arbitrary malformed calls, exceptions, termination, accepted repair correctness, whole item attribute identity, external aliases or physical/cost correctness is inferred. Prepared correction remains unapplied.

Exact next lemma/tactic: sourceUfDryRunExtend_restore_forest. Reuse original capture-derived forest/order/link coverage, the new complete-prefix/dry-run saved-input root and existing clear/update plus saved-value restore-loop lemmas. Derive every original forest binding and item parent/rank without unchanged AFTER premises. Then exact dry-run dispatch, fallback/full-sweep/rebuild probes, full helper source order, candidate edge/fresh-key cleanup, direct/fallback/exception rejection; UF entry/layout separately. D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. R01/D3/snapshot_binding partial; Goal active, manual pauses only.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
raw=Path('/tmp/lnf-uf-dry-run-register.log').read_bytes();(a/'REGISTRATION.log.md').write_bytes(raw);(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
for n in ['make-uf-dry-run.py','finish-uf-dry-run.py','prepare-uf-dry-run-register.py','lnf-uf-dry-run-register.py','validate-uf-dry-run.py']:
 raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==1
assert results['focused_builds'][0]['compiled']==1 and results['focused_builds'][0]['exact_cache_hits']==311
print('Five roots, exact dry-run source binding, actual prefix composition and saved content/ownership frames validated; whole scopes partial.')
