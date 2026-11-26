import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib
f=Path('lnf/formal')
prefix=hashlib.sha256((f/'UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING.json').read_bytes()).hexdigest()
s='''"""Finite prepared UF ESCAPE/reject-tail binding; recursive prefix gate stays pending.

This leaf checks literal AST order and exact proof/source hashes. It never
substitutes for the unchanged recursive source-binding checker or full audit.
"""
import argparse, ast, hashlib, json, re
from pathlib import Path
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, digest, require

PREFIX_SHA = 'PREFIX_PLACEHOLDER'
MODULES = ['SourceUfRejectReturn', 'SourceUfEscapeReject']

def products():
    original = (REPO/'lnf/lnf_inc_unionfind.py').read_bytes()
    prepared = (FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    require(hashlib.sha256(original).hexdigest() == '6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50', 'Original UF changed')
    require(hashlib.sha256(prepared).hexdigest() == '9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96', 'Prepared UF changed')
    for name, sha in FROZEN.items():
        require(hashlib.sha256((REPO/name).read_bytes()).hexdigest() == sha, 'Frozen source changed: '+name)
    prefix = FORMAL/'UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING.json'
    require(hashlib.sha256(prefix.read_bytes()).hexdigest() == PREFIX_SHA, 'Recorded prefix product changed')
    cls = next(n for n in ast.parse(prepared).body if isinstance(n, ast.ClassDef) and n.name == 'UFHybridLNF')
    insertion = next(n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == 'insert_edge')
    reject = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == 'reject')
    rejectTemplate = ast.parse(\'''def reject():
    if not had_succ: self.succ[x].discard(y)
    if not had_pred: self.pred[y].discard(x)
    for n in reversed(newly_added):
        del self.succ[n]; del self.pred[n]
    _restore_uf_insertion(self, saved)
    self.rejected_ops += 1
    if not irreducible_is_error: return False
    raise ValueError("Irreducible")
\''').body[0]
    require(digest(reject) == digest(rejectTemplate), 'Reject cleanup/restore/increment/return/raise order changed')
    escapeTemplate = ast.parse('verdict, body = self._dry_run_extend(head, {x})\\nif verdict == "ESCAPE": return reject()').body
    calls = [i for i,n in enumerate(insertion.body) if isinstance(n, ast.Assign) and digest(n) == digest(escapeTemplate[0])]
    require(len(calls) == 1, 'Actual dry call missing/duplicated')
    start = calls[0]
    require([digest(n) for n in insertion.body[start:start+2]] == [digest(n) for n in escapeTemplate], 'ESCAPE reject dispatch changed')
    roots=[]; moduleHashes={}
    for module in MODULES:
        raw=(FORMAL/('LNF/Reducible/'+module+'.lean')).read_bytes()
        moduleHashes[module]=hashlib.sha256(raw).hexdigest()
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\\w+)',raw.decode(),re.M)]
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
        'status':'finite_leaf_checked_recursive_prefix_pending',
        'whole_scope_closed':False,'correction_applied':False,
        'original_uf_sha256':hashlib.sha256(original).hexdigest(),
        'prepared_uf_sha256':hashlib.sha256(prepared).hexdigest(),
        'reject_ast_sha256':digest(reject),'escape_dispatch_ast_sha256':[digest(n) for n in escapeTemplate],
        'recorded_prefix_product_sha256':PREFIX_SHA,
        'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf',
        'lean_modules_sha256':moduleHashes,'proof_roots':roots,
        'scope':'Native integer counter, native Boolean error flag, ordinary attribute assignment; fixed-vertex empty deletion loop derived by original preamble proof. Explicit normal ESCAPE/cleanup/restore/tail runs; completion tags model False or ValueError(Irreducible), not physical exception allocation.',
        'residual':'No original rejected_ops conservation yet; no early rejection, fallback/rebuild, totality, physical cost or chronological caller-layout proof.'}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    path=FORMAL/'UF_ESCAPE_REJECT_SOURCE_BINDING.json'
    raw=(json.dumps(products(),indent=2)+'\\n').encode()
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Finite ESCAPE leaf product stale')
    print('Finite ESCAPE/reject-tail AST and source/proof hashes checked; recursive prefix remains pending.')
if __name__=='__main__':main()
'''.replace('PREFIX_PLACEHOLDER',prefix)
(f/'source_uf_escape_reject_binding.py').write_text(s)
