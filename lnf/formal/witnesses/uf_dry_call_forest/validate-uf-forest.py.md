import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_dry_call_forest';modules=['SourceUfDryCallForestReceiver','SourceUfDryCallForestInputs','SourceUfDryCallForestDfsFields']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)];assert len(roots)==8
b=json.loads((f/'UF_DRY_CALL_FOREST_SOURCE_BINDING.json').read_text())
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots'];assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for m in modules:
 assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
 assert b['lean_modules_sha256'][m]==hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()
review='''# R01 turn232: actual UF forest entry, restoration and DFS preservation

Exact claim: eight universal roots cover the concrete DSU receiver role, actual dry-call named-field preservation, actual caller lp forest receiver, the forest-entry locals and saved contents, literal forest/link restoration and preservation of all restored DFS observations.

The actual DisjointSet constructor allocates self with logical role71. With original StorageLive, actual forest allocation, djs_forest assignment and every item constructor/store preserve that role; it differs from DFS private-frame role0. This is a constructor conclusion. The whole chronological UF caller connection remains unproved: caller roots retain role71 as an explicit original BEFORE domain, and do not claim the constructor has already been connected to that entry.

Capture derives original lp.djs_forest and frames existing attributes; actual endpoint registration frames lp and retains old owners. Paired graph-set addition preserves native attributes. The actual DFS adapter derives its mixed source history and uses role71 separation; no supplied SourceOuterMemory is used. Every source-selected dry-call outcome preserves names other than parent: allocations and native set changes frame attributes; actual find compression writes only parent. Prefix writes dfs_tree/dfs_int/dfs_revint, and all six actual DFS restore phases preserve the lp field. Literal tuple unpack at dryAfter derives lp, saved forest and link-list locals.

Saved forest dictionary, link list, each saved link row and outer tuple survive the complete child/interleaved/interval/reverse segment. Every phase's row/target owners and private frames follow preceding actual execution, capture selections and pointwise old-owner retention; fresh owners are allowed. The forest-entry theorem packages these derived contents and receiver/locals. Actual SourceUfForestRestoreRun then binds lp assignment and the forest field to the original receiver, clears/updates from the derived saved dictionary, and executes the actual saved-values loop. Original forest native order and every original forest item's parent/rank are restored, using original key-order coverage. The lp reference is restored. The separate suffix theorem preserves all six previously restored DFS observations, including enabled level, both original row dictionaries and every original referenced array; absent level adds no output clause.

Exact BEFORE domain: native maintained successor/predecessor storage, admitted loop/self roles, lp native attribute type/role71 and lp distinct from self, forest role72, original payload and item typing. Actual source capture/selected registrations/add/incremental DFS/dry-call/prefix/restore phases; capture row selections and original key-order coverage. Fixed-vertex paper scope unchanged; endpoint registration remains an internal correction dependency. Actual DFS Jungle/clock/graph/read/semantic-node/caller address domains and chronological role connection remain explicit gaps. No desired AFTER or unchanged target premise, no physical layer and no protected-content oracle are added.

Acceptance met for actual forest entry and literal forest/link restoration preserving the six-field DFS result. Whole UF helper/caller, R01, D3 and snapshot_binding remain partial. Next sourceUfDryCall_restoreForest_loopInputs derives loop-parent/type/count/work/last-size inputs and receivers through the actual suffix, reusing SourceUfForestOuterMemory and existing loop-input roots, then composes literal helper order. Fallback/rebuild, cleanup/all rejection branches, D1/D2, repair/caller correctness, totality, physical/cost/alias gates and both papers remain open. Original audited UF rejection witness and proofs retained; correction prepared/unapplied.

Lean4.35.0-rc3 focused targets checked three changed modules with exact cache reuse; exact sources, logs/SHA and generators retained. The suffix's first check found a mechanical field-name substitution error, fixed before its passing check. Versioned binding inherits the original/prepared hashes and all literal dry-call, complete restore-helper and predecessor guards. Source hash binding is not a universal proof by finite replay. No full audit manually run; controller audits after trusted immutable Stop capture. No whole claim status or Goal completion advanced.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-forest-entry.py','make-uf-forest-inputs.py','make-uf-forest-dfs.py','prepare-uf-forest-register.py','lnf-uf-forest-register.py','lnf-uf-forest-register.log','validate-uf-forest.py','lnf-uf-forest-dfs-1.log']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(r['focused_builds'])==3 and all(x['compiled']==1 for x in r['focused_builds'])
print('Validated eight actual UF forest roots, inherited binding, exact checked sources and evidence; whole scopes partial.')
