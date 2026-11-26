"""Finite actual UF outer traversal binding; recursive prefix gate stays pending."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_sweep_header_binding import products as header_products
from source_offline_crosscheck_binding import DSU_TEMPLATES
from source_dfs_d3_binding import FORMAL,REPO,digest,require
OUTER='''def modeled():
    for widx in reversed(dfs_revint):
        w = dfs_revint[widx]
        if w == 0 or dfs_int[w][1] == widx: continue
        for z in loopBody:
            loopParent[z] = w
            lp.union(w, z, True)
'''
def products():
    prior=header_products();path=FORMAL/'UF_SWEEP_HEADER_SOURCE_BINDING.json'
    require((json.dumps(prior,indent=2)+'\n').encode()==path.read_bytes(),'Prior header binding changed')
    sources=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py',REPO/'graph.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    expected=ast.parse(OUTER).body[0].body[0];sweeps=[]
    for p in sources[:2]:
        sweep=next(n for n in ast.parse(p.read_bytes()).body if isinstance(n,ast.FunctionDef) and n.name=='_full_uf_sweep')
        outer=sweep.body[4]
        require(isinstance(outer,ast.For) and not outer.orelse,'Outer loop shape changed')
        require(digest(outer.target)==digest(expected.target) and digest(outer.iter)==digest(expected.iter),'Reverse traversal changed')
        require([digest(n) for n in outer.body[:2]]==[digest(n) for n in expected.body[:2]],'Actual head/skip changed')
        require(len(outer.body)==8 and digest(outer.body[7])==digest(expected.body[2]),'Actual parent write/ordered union changed')
        sweeps.append(sweep)
    dsu=next(n for n in ast.parse(sources[2].read_bytes()).body if isinstance(n,ast.ClassDef) and n.name=='DisjointSet')
    methods={n.name:n for n in dsu.body if isinstance(n,ast.FunctionDef)}
    require(digest(methods['union'])==digest(ast.parse(DSU_TEMPLATES['union']).body[0]),'Actual ordered union changed')
    module=FORMAL/'LNF/Reducible/SourceUfSweepOuter.lean';raw=module.read_bytes()
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'Source changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_header_leaf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_sha256':hashes,'outer_template_ast_sha256':digest(expected),'unmodeled_return_ast_sha256':[digest(n) for n in sweeps[0].body[5:]],'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Actual reverse dictionary-key traversal, head/skip guard, UF header, native parent write then ordered union per actual body enumeration; general private-memory induction and immediate actual-prefix composition, normal and ValueError paths.','residual':'Return tuple/rebuild result fields/counters; chronological caller history/semantic layout; semantic loop correctness, totality/physical, recursive binding gate, whole D3/snapshot and both papers.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse,resource
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_OUTER_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'UF outer binding stale')
    print('Finite UF outer traversal/parent writes/ordered union binding checked; return and recursive gate remain open.')
