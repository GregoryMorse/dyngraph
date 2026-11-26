import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_rebuild_sweep';source=f/'LNF/Reducible/SourceUfRebuildSweepResult.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_rebuild_sweep_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_REBUILD_SWEEP_SOURCE_BINDING.json').read_bytes()
names=['sourceUfRebuild_sweepResultFields','sourceUfRebuild_sweepStorage','sourceUfRebuild_dfsSweepStorage'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfRebuildSweepResult' in (f/'LNF.lean').read_text()
review='# R01 turn268: actual rebuild sweep result assignments and storage\n\nExact claim: sourceUfRebuild_sweepResultFields derives actual receiver lp,\nloopParent and looptype refs from SAME complete normal sweep, actual allocated\nreturn tuple, native unpack/arity/local selections and three ordered assignments.\nsourceUfRebuild_sweepStorage preserves CallerGraphStorage and private receiver\nownership. sourceUfRebuild_dfsSweepStorage immediately composes actual DFS first\nstatement and actual second sweep statement, deriving ordinary caller storage\nat their boundary from BEFORE live succ/pred registries/private owner/pred read.\n\nDomain: result fields need actual evaluated call/sweep/unpack/writes alone.\nStorage root adds ordinary BEFORE CallerGraphStorage/private receiver ownership.\nChronological root takes ordinary BEFORE StorageLive, succ/pred graph registries,\nprivate receiver owner and pred field plus actual SAME DFS and sweep runs. No\nAFTER memory/reads/contents/domain/ownership or SourceOuterMemory premises.\nEvery native assignment uses exact previous endpoint. Tuple locals follow actual\nreturn allocation equality, not desired refs as supplied postconditions. General\nnative role/type separation frames preserve DFS attributes, graph dictionaries\nand graph sets, including possible allowed aliasing; no token exclusions. The\nprivate frame tactics are reused from the passed DFS result/storage module.\nNo semantic loop-correctness/termination or physical/cost theorem is claimed.\n\nAcceptance: focused Lean4.35.0-rc3 passed first attempt, 1 compiled/532 exact cache\nhits. Three roots/import/audit registrations and partial snapshot claim evidence.\nFinite binder checks exact second rebuild statement AST in original/prepared,\nreuses unchanged argument/return finite leaves, checks whole sources before/after,\nLean module/root hashes and explicit unmodeled suffix ASTs. Recursive source gate\nremains pending preserved256MiB failures; finite leaf cannot clear it. No whole\nledger promotion, source/checker/guard/resource change or correction application.\nPrior proofs, original sources/prepared correction and audited UF witness retained.\n\nNext sourceUfRebuild_counterSuffixStorage binds actual Counter/loopcounts/work/\nlast_size/rebuilds suffix and preserves these derived fields/storage, then compose\ncomplete normal rebuild/initializer. Reuse existing native dictionary/list/int\nmodels, no added interpreter/allocator layer. Other rejection paths, chronological\nfixed-vertex histories, current jungle/clock/semantic-node correspondence and\nsemantic correctness remain. D3/R01/snapshot partial; D1/D2, repair/caller,\ntotality, physical/cost and both papers incomplete. General restoration false;\nGoal active and all original proof/completion gates preserved.\n'
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_rebuild_sweep_binding.py',f/'UF_REBUILD_SWEEP_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-rebuild-sweep-registration.py','lnf-uf-rebuild-sweep-register.py','lnf-uf-rebuild-sweep-register.log','validate-uf-rebuild-sweep.py']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,532)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual UF rebuild sweep result fields/storage and chronological DFS composition; three roots registered, finite binding/evidence hashes checked. Counter suffix, recursive gate and whole D3 remain open. Goal active.')
