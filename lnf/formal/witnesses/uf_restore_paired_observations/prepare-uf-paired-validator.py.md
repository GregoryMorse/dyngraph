import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/validate-uf-reject-restore.py').read_text()
s=s.replace('witnesses/uf_reject_restore_graph','witnesses/uf_restore_paired_observations')
a=s.index("module='SourceUfRejectRestoreGraph'");b=s.index('# Focused NEW',a)
s=s[:a]+'''modules=['SourceUfRestorePairedRollback','SourceUfSnapshotObservations']
sources=[f/'LNF/Reducible'/f'{m}.lean' for m in modules]
roots=['LNF.Reducible.DfsD3.'+n for source in sources for n in re.findall(r'^theorem (\\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfReject_restoreHelper_pairedRollback','LNF.Reducible.DfsD3.sourceUfReject_restoreHelper_snapshotObservations']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for module in modules:assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
''' +s[b:]
s=s.replace("'lean_module_sha256':hashlib.sha256(source.read_bytes()).hexdigest()","'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest() for source in sources}")
a=s.index("review='");b=s.index("(a/'SOURCE_SCOPE_REVIEW.md')",a)
s=s[:a]+'''review="""# R01 turn247: complete helper paired rollback and snapshot observations

Exact claim: the actual fixed-vertex preamble binds empty registration and the
had-edge flags. Paired insertion, insertion DFS, dry call, conditional cleanup
and COMPLETE normal restore helper preserve the original successor/predecessor
dictionary objects and every original graph-row integer membership. Both row
aliasing and x=y are admitted. This is extensional set membership, not native
set enumeration order or physical equality.

The combined theorem conjoins that result with the existing original-source
DFS, reverse/interval/child rows, loop parents/types/counts, scheduler work and
last_size, UF forest object and all original item parent/rank observations.
The proof applies existing snapshot results, rather than replacing their domain.

Domain: ORIGINAL maintained backend/successor storage and predecessor registry;
auxiliary roles/exclusions; self ownership/exclusions; native lp typing,
lp/self separation and role71; forest72; payload reads and old forest item
typing; original integer graph sets and x/y row reads. Combined theorem requires
original forest key coverage. Actual normal phase runs are premises. No desired
AFTER read/content/frame/storage, saved-content equality or SourceOuterMemory
is supplied. Owner and helper-entry frames are derived with existing lemmas.

Acceptance: two focused Lean4.35.0-rc3 passes, one compiled/355 cache and one
compiled/356 cache. No unchanged recheck. One failed paired proof attempt is
retained; its function equality was fixed by introducing the integer argument.
Whole ledger scopes remain partial. Original source, prepared source, witnesses,
checker/resource guards and prior proofs are preserved. Correction remains
prepared_unapplied and general_restoration_proved=false.

Finite next gap: sourceUfReject_rejectionDispatch must bind actual reject branch,
cleanup/helper and rejected_ops increment/return chronology to these observations.
The theorem does not yet prove actual rejection dispatch or normal completion.
Actual self.succ/self.pred receiver binding, original forest coverage/DSU role71
from chronological construction, chronological Jungle/graph/read/self/operand/
semantic-node layout, fallback/rebuild, D1/D2, repair/caller, totality and
physical/cost remain open. Both papers and Goal remain incomplete/active.
Recursive source-binding validation remains pending preserved 256MiB failures;
focused frozen hashes and AST inputs below do not discharge that gate.
"""
''' +s[b:]
a=s.index("for name in ['make-uf-reject");b=s.index("for p in a.glob",a)
s=s[:a]+'''for name in ['make-uf-helper-paired.py','make-uf-snapshot-observations.py','prepare-uf-paired-registration.py','prepare-uf-paired-validator.py','lnf-uf-paired-register.py','lnf-uf-paired-register.log','validate-uf-paired.py','lnf-uf-helper-paired-1.log','lnf-uf-helper-paired-1-lean.log','SourceUfRestorePairedRollback-attempt1.lean']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\\n')
for source in sources:
 name='CHECKED_'+source.name+'.md';raw=source.read_bytes();(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\\n')
''' +s[b:]
s=s.replace('[(1,353),(1,354)]','[(1,355),(1,356)]')
s=s.replace('paired rollback/guard composition and recursive source binding remain pending','actual rejection dispatch and recursive source binding remain pending')
Path('/tmp/validate-uf-paired.py').write_text(s)
