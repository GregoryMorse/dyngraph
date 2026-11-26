"""Versioned binding of actual UF graph registration snapshot frames."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, ast, hashlib, json, re
from pathlib import Path
import source_uf_dfs_registration_memory_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
REPO=F.parent.parent
sha=lambda data:hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_DFS_REGISTRATION_MEMORY_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode()
    source=(REPO/'graph.py').read_bytes()
    dsu=next(n for n in ast.parse(source).body if isinstance(n,ast.ClassDef) and n.name=='DisjointSet')
    method=next(n for n in dsu.body if isinstance(n,ast.FunctionDef) and n.name=='makeSet')
    item=next(n for n in dsu.body if isinstance(n,ast.ClassDef) and n.name=='DisjointSetItem')
    init=next(n for n in item.body if isinstance(n,ast.FunctionDef) and n.name=='__init__')
    templates=['def makeSet(self, x):\n if not x in self.djs_forest:\n  self.djs_forest[x] = DisjointSet.DisjointSetItem(x)\n','def __init__(self, x):\n self.value = x\n self.parent = self\n self.rank = 0\n']
    dump=lambda n:ast.dump(n,include_attributes=False)
    for actual,template in zip([method,init],templates):assert dump(actual)==dump(ast.parse(template).body[0])
    dfs_source=(REPO/'dfs.py').read_bytes()
    dfs_method=next(n for n in ast.parse(dfs_source).body if isinstance(n,ast.FunctionDef) and n.name=='add_node_dfs')
    dfs_template="""def add_node_dfs(dfs_tree, dfs_int, dfs_revint, n):
 dfs_tree.add_node(n)
 dfs_tree.add_edge(dfs_tree.virtual_root, n)
 l = dfs_int[dfs_tree.virtual_root][1]
 dfs_int[n] = [l, l + 1]; dfs_revint[l] = dfs_revint[l + 1] = n
 dfs_int[dfs_tree.virtual_root][1] += 2; dfs_revint[dfs_int[dfs_tree.virtual_root][1]] = dfs_tree.virtual_root
"""
    assert dump(dfs_method)==dump(ast.parse(dfs_template).body[0])
    uf_source=(REPO/'lnf/lnf_inc_unionfind.py').read_bytes()
    uf_class=next(n for n in ast.parse(uf_source).body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
    uf_method=next(n for n in uf_class.body if isinstance(n,ast.FunctionDef) and n.name=='add_node')
    uf_template="""def add_node(self, n):
 self.succ[n] = set(); self.pred[n] = set()
 dfs.add_node_dfs(self.dfs_tree, self.dfs_int, self.dfs_revint, n)
 self.loopParent[n] = 0; self.looptype[n] = NONHEADER
 self.lp.makeSet(n)
 self.work += 1
"""
    assert dump(uf_method)==dump(ast.parse(uf_template).body[0])
    module='SourceUfGraphRegistrationMemory' ;data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    assert len(roots)==5
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','preceding_binding_sha256':sha(previous),'original_source':'graph.py','original_source_sha256':sha(source),'uf_source_sha256':sha(uf_source),'uf_add_node_ast_sha256':sha(dump(uf_method).encode()),'dfs_source_sha256':sha(dfs_source),'add_node_dfs_ast_sha256':sha(dump(dfs_method).encode()),'makeSet_ast_sha256':sha(dump(method).encode()),'item_constructor_ast_sha256':sha(dump(init).encode()),'lean_modules':[{'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots}],'proof_roots':roots,'closed_clause':'Actual fresh successor/predecessor graph-cell stores preserve captured UF/DFS snapshot objects, owners and registries. Reuses SnapshotPayloadFrame allocation/dictionary and saved-memory transport. Two-store theorem follows literal UF add_node source order.', 'domain':'Ordinary BEFORE StorageLive, graph dictionary owners with role5, captured UfInsertionSavedMemory and actual SourceGraphCellStoreRun allocation/write transitions. Intermediate live/owners derived from first store; no supplied AFTER frame. Full UF add_node, registration and rejection caller remain uncomposed.', 'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,'residual':'LoopParent/type/work native assignments then complete UF add_node composition; registration/DFS/sweep/rebuild/shared rejection, original item/self domain, graph cleanup, all17 legal reads, enabled callbacks, D1/D2/repair/totality/physical/cost remain open.'}

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');args=parser.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_GRAPH_REGISTRATION_MEMORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Actual UF graph registration saved-memory frames bound; predecessors preserved.')
if __name__=='__main__':main()
