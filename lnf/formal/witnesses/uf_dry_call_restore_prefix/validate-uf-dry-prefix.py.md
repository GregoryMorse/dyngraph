import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_dry_call_restore_prefix';modules=['SourceUfDryCallRestorePrefix']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
binding=json.loads((f/'UF_DRY_CALL_RESTORE_PREFIX_SOURCE_BINDING.json').read_text())
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:
 assert r in row['proof_roots']
 assert '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
review='''# R01 turn226 restore-prefix statement/domain review

The exact claim is saved native/outer input protection and original DFS receiver binding through the actual prepared correction restore prefix after the complete capture/registration/candidate-add/DFS/source-selected dry-call prefix. This closes a finite restore-helper dependency; R01/D3/snapshot_binding remain partial and the correction remains unapplied. The original Python source and audited kernel rejection witness are preserved. Fixed-vertex paper scope is unchanged.

sourceUfRestorePrefix_savedInputs derives all seven saved-input clauses after actual outer17 and inner6 unpack and the three self attribute assignments. It accepts ordinary BEFORE memory, contents and owners, with actual SourceUfInsertionRestorePrefixRun. It derives protection using existing scalar-write owner/saved-memory lemmas and actual array/dictionary frames. A private nested dictionary/row and optional-level contents transport is proved from those frames; it does not use an ExistingObjectFrame over attribute objects or assume whole-heap equality. No SourceOuterMemory or desired AFTER premise is introduced.

sourceUfRestorePrefix_savedReferences uses the exact saved outer tuple to determine the local tree, interval and reverse values. Existing attribute-write read lemmas prove the sequential writes preserve previous field assignments and establish the three original references. This removes the old SourceUfOperationsRun-only restriction: the prefix root works after the actual potentially mutating caller/DFS/dry-call chain.

sourceUfDryCall_restorePrefix_savedInputs discharges every intermediate saved-input and tuple requirement using the already checked original capture, selected endpoint registration, paired edge add, incremental DFS, exact source-selected back/cross dispatch, singleton seed allocation and dry-run. Its conclusion contains all seven saved-input clauses plus the three restored field reads. The run is the actual source prefix, rather than a supplied protection or desired-state certificate.

Source binding is versioned atop UF_DRY_CALL_RESTORE_SOURCE_BINDING, executes all inherited guards and preserves the exact dispatch/call, entire restore-helper AST and frozen sources. Python AST matching binds source statements; it is not a universal proof by replay. Universal finite normal-history protection is proved in Lean.

Acceptance: every saved native/outer content and required owner survives this actual restore prefix, and the three DFS receiver fields equal the originals. Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4 passed one changed module with 314 exact cache hits. First attempt failed on owner-only structure transport and a reserved binder; corrected by explicit fieldwise owner transport and binder rename. Both logs, exact final checked source and scripts are retained with SHA. Three roots registered for trusted capture/controller audit; no manual full audit and no whole row promotion.

Residual domain: logical plain-integer native containers and finite normal source runs. Original BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and original payload/item typing remain explicit. Existing DFS adapter entry Jungle/clock, graph and all17 read requirements are not yet derived for the UF caller. Complete self/operand/semantic-node address layout is open. No exception/termination, external-alias, physical Python allocation or cost correctness is inferred.

Next sourceUfDryCall_restorePrefix_rowsDomain: preserve exact raw saved row-dictionary references through the actual prefix chain (decoded row values alone do not establish reference identity), combine capture-derived row selection/freshness with saved contents and native target typing, then apply existing complete old-row restoration. Whole helper ordering/interleaves including lp receiver, fallback/full-sweep/rebuild probes, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection remain. D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Goal active, manual pauses only.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['lnf-uf-dry-prefix-1.log','lnf-uf-dry-prefix-register.log']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for name in ['make-uf-dry-prefix.py','fix-uf-dry-prefix.py','prepare-uf-dry-prefix-register.py','lnf-uf-dry-prefix-register.py','validate-uf-dry-prefix.py']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(r['compiled'],r['exact_cache_hits']) for r in results['focused_builds']]==[(1,314)]
assert len((f/'PROGRESS.md').read_text().split())<400
print('Validated three restore-prefix roots, literal inherited binding, focused pass and checked source/log evidence. Whole scopes partial.')
