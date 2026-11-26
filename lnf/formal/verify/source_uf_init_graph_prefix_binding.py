"""Finite UF initializer prefix binding; full rebuild/history and recursive gates stay open."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, ast, hashlib, json, re
from source_uf_escape_reject_binding import products as escape_products
from source_dfs_d3_binding import FORMAL, REPO, digest, require

MODULES = ['SourceUfRejectBoundObservations', 'SourceUfInitGraphPrefix']
TEMPLATE = '''def __init__(self, root, rebuild_factor=8):
    self.root = root
    self.rebuild_factor = rebuild_factor
    self.succ = {root: set()}
    self.pred = {root: set()}
    self.rebuilds = self.fast_path_ops = self.fallback_ops = self.rejected_ops = 0
    self._rebuild()
'''

def products():
    old = escape_products()
    require((json.dumps(old, indent=2)+'\n').encode() == (FORMAL/'UF_ESCAPE_REJECT_SOURCE_BINDING.json').read_bytes(), 'Prior finite leaf changed')
    template = ast.parse(TEMPLATE).body[0]
    paths = [REPO/'lnf/lnf_inc_unionfind.py', FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py']
    hashes = {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    for p in paths:
        cls = next(n for n in ast.parse(p.read_bytes()).body if isinstance(n, ast.ClassDef) and n.name == 'UFHybridLNF')
        init = next(n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == '__init__')
        require(digest(init) == digest(template), 'UF initializer literal prefix/order/default or trailing rebuild call changed')
    roots = []; modules = {}
    for module in MODULES:
        raw = (FORMAL/('LNF/Reducible/'+module+'.lean')).read_bytes()
        modules[module] = hashlib.sha256(raw).hexdigest()
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)', raw.decode(), re.M)]
    require(hashes == {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}, 'Source changed during check')
    return {'schema_version':1, 'claim_id':'red:inline:snapshot_binding',
        'status':'finite_leaf_checked_recursive_prefix_pending', 'whole_scope_closed':False,
        'correction_applied':False, 'source_sha256':hashes, 'initializer_ast_sha256':digest(template),
        'modeled_prefix_ast_sha256':[digest(n) for n in template.body[:-1]],
        'unmodeled_trailing_rebuild_call_ast_sha256':digest(template.body[-1]),
        'reused_escape_leaf_sha256':hashlib.sha256((FORMAL/'UF_ESCAPE_REJECT_SOURCE_BINDING.json').read_bytes()).hexdigest(),
        'lean_modules_sha256':modules, 'proof_roots':roots,
        'scope':'Native integer root, native attribute receiver; literal root and factor writes, RHS empty set then singleton dictionary for succ and pred, left-to-right chained zero counter writes; ends BEFORE _rebuild(). Existing native allocation and owned attribute-write semantics reused.',
        'finite_dependency':'Derive original self.succ/self.pred and rejected_ops reads needed by the prepared normal ESCAPE caller theorem from chronological initialization; only their initial origin is proved here.',
        'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf',
        'residual':'Carry reads through actual _rebuild and legal history; scratch/forest/DSU layout, other rejection paths, whole D3, D1/D2, accepted caller correctness, totality and physical/cost remain open.'}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write', action='store_true');args=parser.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_INIT_GRAPH_PREFIX_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw, 'Initializer finite binding product stale')
    print('Finite initializer prefix and proof/source hashes checked; rebuild/history and recursive prefix remain open.')
if __name__ == '__main__':main()
