"""Versioned binding of capture-derived actual makeSet caller inputs."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, ast, hashlib, json, re
from pathlib import Path
import source_uf_make_set_saved_memory_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root()
REPO=F.parent.parent
sha=lambda data:hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_MAKE_SET_SAVED_MEMORY_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode()
    source=(REPO/'graph.py').read_bytes()
    dsu=next(n for n in ast.parse(source).body if isinstance(n,ast.ClassDef) and n.name=='DisjointSet')
    method=next(n for n in dsu.body if isinstance(n,ast.FunctionDef) and n.name=='makeSet')
    item=next(n for n in dsu.body if isinstance(n,ast.ClassDef) and n.name=='DisjointSetItem')
    init=next(n for n in item.body if isinstance(n,ast.FunctionDef) and n.name=='__init__')
    templates=['def makeSet(self, x):\n if not x in self.djs_forest:\n  self.djs_forest[x] = DisjointSet.DisjointSetItem(x)\n','def __init__(self, x):\n self.value = x\n self.parent = self\n self.rank = 0\n']
    dump=lambda n:ast.dump(n,include_attributes=False)
    for actual,template in zip([method,init],templates):assert dump(actual)==dump(ast.parse(template).body[0])
    module='SourceUfCaptureMakeSet';data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
    roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)]
    assert len(roots)==3
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','preceding_binding_sha256':sha(previous),'original_source':'graph.py','original_source_sha256':sha(source),'makeSet_ast_sha256':sha(dump(method).encode()),'item_constructor_ast_sha256':sha(dump(init).encode()),'lean_modules':[{'lean_module':module,'lean_module_sha256':sha(data),'proof_roots':roots}],'proof_roots':roots,'closed_clause':'sourceUfInsertionCapture_forestRead transports the actual capture forest read through existing-object equality. sourceUfCapture_makeSet_savedMemory derives captured live storage, original forest72 ownership and saved snapshot memory from actual capture/history, then composes actual makeSet. sourceUfMakeSetRun_attributeFrame preserves entire original attribute objects, deriving dictionary separation from native types.', 'domain':'Ordinary BEFORE maintained DFS storage, original lp attribute typing and forest private72 role; actual prepared capture and original makeSet transitions. No intermediate saved-memory or live-storage certificate, AFTER equality or address-separation oracle. Full add_node/rejection caller remains uncomposed.', 'whole_snapshot_binding_closed':False,'whole_D3_closed':False,'physical_native_refinement_complete':False,'residual':'Prove actual add_node_dfs captured private-memory protection, then remaining graph/loop writes and complete registration/DFS/sweep/rebuild/shared rejection. Original item/self constructor domain, graph cleanup, legal D3/all17 reads, D1/D2/repair/totality/physical/cost remain open.'}
def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');args=parser.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_CAPTURE_MAKE_SET_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Capture-derived makeSet caller bridge bound; predecessors preserved.')
if __name__=='__main__':main()
