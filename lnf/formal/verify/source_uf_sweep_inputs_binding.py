"""Finite UF sweep call argument binding; sweep execution remains unproved here."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_rebuild_dfs_binding import products as rebuild_products
from source_dfs_d3_binding import FORMAL,REPO,digest,require

def products():
    prior=rebuild_products()
    prior_path=FORMAL/'UF_REBUILD_DFS_SOURCE_BINDING.json'
    require((json.dumps(prior,indent=2)+'\n').encode()==prior_path.read_bytes(),'Prior DFS rebuild binding changed')
    paths=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    template=ast.parse('self.lp, self.loopParent, self.looptype = _full_uf_sweep(self.pred, self.dfs_tree, self.dfs_int, self.dfs_revint)').body[0]
    sweeps=[]
    for path in paths:
        parsed=ast.parse(path.read_bytes())
        cls=next(n for n in parsed.body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
        method=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_rebuild')
        require(digest(method.body[1])==digest(template),'Actual sweep call argument order changed')
        sweeps.append(next(n for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name=='_full_uf_sweep'))
    require(digest(sweeps[0])==digest(sweeps[1]),'Original/prepared sweep differs')
    module=FORMAL/'LNF/Reducible/SourceUfRebuildSweepInputs.lean';raw=module.read_bytes()
    evaluator='''def sourceUfSweepArguments (heap : Heap) (self : Nat) : Option (Value × Value × Value × Value) := do
  let pred ← readAttribute heap (.reference self) "pred"
  let tree ← readAttribute heap (.reference self) "dfs_tree"
  let intervals ← readAttribute heap (.reference self) "dfs_int"
  let reverse ← readAttribute heap (.reference self) "dfs_revint"
  return (pred,tree,intervals,reverse)'''
    require(evaluator in raw.decode(),'Native sweep argument evaluator changed')
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},'Sources changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'source_sha256':hashes,'sweep_call_statement_ast_sha256':digest(template),'sweep_body_ast_sha256':digest(sweeps[0]),'reused_rebuild_leaf_sha256':hashlib.sha256(prior_path.read_bytes()).hexdigest(),'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Only native left-to-right evaluation of self.pred, self.dfs_tree, self.dfs_int, self.dfs_revint at second rebuild statement. Before-state graph registries/live/private caller ownership and predecessor field plus SAME actual DFS first statement derive native argument tuple, backend storage, predecessor registry and caller owner. No AFTER premise.','unmodeled':'Sweep body, return tuple/unpack and lp/loopParent/looptype assignment; rebuild counters and suffix; initializer/legal-history closure; whole D3 and both papers.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_INPUTS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Sweep inputs finite product stale')
    print('Finite UF sweep arguments bound; sweep body and whole-scope gates remain open.')
