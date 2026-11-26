import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys,shutil
f=Path('lnf/formal');a=f/'witnesses/uf_reject_actual_receivers';sources=[f/'LNF/Reducible'/n for n in ['SourceUfRejectActualReceivers.lean','SourceUfCandidateDfsArguments.lean']]
sys.path.insert(0,str(f.resolve()))
import source_uf_escape_reject_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_ESCAPE_REJECT_SOURCE_BINDING.json').read_bytes()
roots=['LNF.Reducible.DfsD3.'+n for source in sources for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert len(roots)==2
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for source in sources:assert 'import LNF.Reducible.'+source.stem in (f/'LNF.lean').read_text()
review='# R01 turn251: shared receiver execution and actual candidate DFS arguments\n\nExact claim: sourceUfReject_dryEscape_actualReceiverCalls composes the selected\nsucc/pred frames on ONE actual ESCAPE execution. Candidate native successor\nadd, intermediate predecessor attribute/subscript reads and predecessor add\nare exposed. The actual rejection constructor supplies shared dry/cleanup/\nrestore/tail states. Both graph fields are retained at final. Each conditional\ndiscard uses its original guard, including skipped branches; available reads\nare not claimed to be evaluations of skipped source expressions.\n\nThe proof uses the prior selected-field root for registered/probed/final reads,\nthen cases on the ACTUAL rejection run before deriving both dry-state reads\nand applying sourceUfRejectCleanup_graphReceiverEvaluations. It does not choose\nunrelated existential witnesses for the two field proofs. Candidate evaluation\nuses the same actual edge run. No runtime constructor or source semantics layer\nis added, and no desired AFTER read/frame/content/storage is supplied.\n\nExact original domain: maintained backend/pred registry; BEFORE native integer\nsuccessor/predecessor rows and x/y graph reads; original self.succ/self.pred\nreferences; self private ownership token != 0 for the DFS observer frame; actual\npreamble/edge/DFS/normal dry ESCAPE rejection. Both actual membership booleans\nare bound by the fixed-vertex preamble theorem, not assumed false.\n\nsourceUfInsertionPreamble_candidateDfsArguments proves self.dfs_tree, dfs_int,\ndfs_revint and succ reads at inserted, the actual candidate DFS argument\nentry. The three ORIGINAL DFS argument reads are extracted from the actual\ncapture constructor, not supplied as premises. Original native graph reads\nand fixed-vertex guard binding derive registered=captured; capture and native\nedge frames preserve the attribute object. This second theorem requires no\nself ownership, DFS/rejection run, AFTER read, or SourceOuterMemory premise.\nThe only original self attribute premise is its succ receiver read.\n\nAcceptance: both changed targets passed Lean4.35.0-rc3 on first attempt, one\ncompiled/362 exact cache and one compiled/363 cache. Two public roots registered.\nOriginal/prepared/frozen source and finite exact AST leaf remain unchanged and\nvalidate. Recursive prefix source validation remains pending the preserved\n256MiB failure, not discharged by this focused hash/leaf check. No checker,\nresource limit, full audit or correction application changed in this turn.\n\nExact next lemma: sourceUfReject_dryEscape_boundObservations, composing existing\ncomplete snapshot/counter/completion observations with these shared receiver\nand capture-derived candidate argument roots in the existing whole original\ndomain. Then derive BEFORE self graph receivers and scratch/forest/DSU layout\nfrom chronological constructor/legal history; current supplied BEFORE reads\nare not claimed to follow from constructors already.\n\nWhole paper D3 still concerns actual dfs.py NON-ADOPTING insertion and NON-TREE\ndeletion preserving all jungle/tree, interval and reverse fields. The UF\nadopting/rejected witness is retained and concerns caller rollback. These new\nresults address only one normal prepared caller ESCAPE path. Current legal\nhistory/constructor reads and Jungle/clock/node layout, early rejection and\nfallback/rebuild remain open. D1/D2, accepted repair/caller correctness, totality,\nphysical/cost and both papers remain incomplete. Correction prepared_unapplied,\ngeneral_restoration_proved=false; Goal active. Whole row statuses stay partial.\n'
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':roots,'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest() for source in sources},'reused_exact_runtime_leaf_sha256':hashlib.sha256(raw).hexdigest(),'runtime_leaf_validation':'passed_unchanged_exact_AST_and_frozen_sources','new_runtime_constructors':False,'whole_scope_closed':False,'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged','acceptance':'shared actual receiver execution and capture-derived candidate DFS arguments','remaining_composition':'complete snapshot/counter/completion observations with shared receiver and DFS arguments'}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
paths=sources+[Path('/tmp')/n for n in ['make-uf-actual-receivers.py','make-uf-dfs-arguments.py','prepare-uf-actual-registration.py','lnf-uf-actual-register.py','lnf-uf-actual-register.log','prepare-uf-actual-validation.py','validate-uf-actual-receivers.py']]
for p in paths:
 data=p.read_bytes();name=p.name+'.md';(a/name).write_bytes(data)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,362),(1,363)]
assert r['recursive_source_binding_validation']=='pending_resource_failure' and not r['whole_scopes_closed']
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: two focused roots; finite unchanged source leaf; scope, residual composition and evidence hashes checked. Recursive prefix and whole caller/D3 partial.')
