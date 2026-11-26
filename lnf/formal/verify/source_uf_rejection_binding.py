"""Bind preserved UF edition, computed kernel witness and unapplied correction."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, ast, hashlib, json, re
from pathlib import Path
import source_root_list_labels_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root(); R=F.parent.parent
ORIGINALS={'dfs.py':'46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c',
'graph.py':'d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd',
'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50'}
MODULE='SourceUfRejectionWitness'
CORRECTED='lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py'
def sha(data):return hashlib.sha256(data).hexdigest()
def function(tree,qualified):
    node=tree
    for name in qualified.split('.'):
        node=next(n for n in node.body if isinstance(n,(ast.ClassDef,ast.FunctionDef)) and n.name==name)
    return node

def products():
    previous=(F/'ROOT_LIST_LABELS_SOURCE_BINDING.json').read_bytes()
    assert previous==preceding.products(),'Prior eighty source bindings differ'
    for p,h in ORIGINALS.items():assert sha((R/p).read_bytes())==h,p
    original=ast.parse((R/'lnf/lnf_inc_unionfind.py').read_text())
    corrected=ast.parse((R/CORRECTED).read_text())
    insertion=function(original,'UFHybridLNF.insert_edge')
    old_fallback=function(insertion,'fallback')
    old_try=next(n for n in old_fallback.body if isinstance(n,ast.Try))
    calls=[ast.unparse(n.func) for n in ast.walk(old_try.handlers[0]) if isinstance(n,ast.Call)]
    assert 'self._rebuild' in calls and '_restore_dfs' not in calls
    new_insertion=function(corrected,'UFHybridLNF.insert_edge')
    new_fallback=function(new_insertion,'fallback')
    new_try=next(n for n in new_fallback.body if isinstance(n,ast.Try))
    assert len(new_try.handlers[0].body)==1
    assert ast.unparse(new_try.handlers[0].body[0])=='return reject()'
    assignments=[n for n in new_insertion.body if isinstance(n,ast.Assign)]
    assert ast.unparse(assignments[0])=='saved = _snapshot_uf_insertion(self)'
    reject=function(new_insertion,'reject')
    calls=[ast.unparse(n.func) for n in ast.walk(reject) if isinstance(n,ast.Call)]
    assert '_restore_uf_insertion' in calls and 'undo_new_nodes' not in calls
    lean=(F/'LNF/Reducible'/(MODULE+'.lean')).read_bytes()
    roots=['LNF.Reducible.UfRejection.'+n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',lean.decode(),re.M)]
    theorem_roots=['LNF.Reducible.UfRejection.'+n for n in re.findall(r'^theorem\s+(\w+)',lean.decode(),re.M)]
    assert len(roots)==len(set(roots)) and len(theorem_roots)==12
    paths=['lnf/lnf_inc_unionfind.py','dfs.py','graph.py']
    functions={paths[0]:['UFHybridLNF.__init__','UFHybridLNF._rebuild','UFHybridLNF.add_node','UFHybridLNF.insert_edge','_full_uf_sweep'],
               paths[1]:['do_dfs','add_node_dfs','do_inc_add_edge_dfs','do_isBackEdge','do_isAncestor','range_overlap','range_subsetof'],
               paths[2]:['Tree.__init__','Tree.add_node','Tree.add_edge','Tree.remove_edge','Tree.lca','Tree.isAncestor','DisjointSet.__init__','DisjointSet._find_internal','DisjointSet._union_internal']}
    templates={}
    for path,names in functions.items():
        tree=ast.parse((R/path).read_text())
        for name in names:
            n=function(tree,name)
            templates[path+'#'+name]={'lines':[n.lineno,n.end_lineno], 'ast_sha256':sha(ast.dump(n,include_attributes=False).encode())}
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','preceding_binding_count':80,
            'preceding_binding_sha256':sha(previous),'frozen_original_sources':ORIGINALS,
            'source_templates_python_ast_version':'Python 3.9; whole source byte hashes authoritative across interpreter AST editions',
            'source_templates':templates,'lean_module':MODULE,'lean_module_sha256':sha(lean),'proof_roots':roots,'theorem_roots':theorem_roots,
            'kernel_scope':'Computed source value-path counterexample: constructor, four registrations, six accepted operations, candidate rebuild/sweep escape, withdrawal and second rebuild. Universal DFS value rollback is false on these reachable finite paths.',
            'domain':'Default root-zero Tree with depth/validation disabled; complete ordinary fixture dictionaries; explicit ascending native set enumeration; singleton-root find; empty graph-search clear rows; tracked work/lastSize and factor 1000000 budget guards; finite fuel returning none on exhaustion or unmodelled dispatch. No claimed full UF semantics.',
            'not_assumed':['recorded before/after DFS','recorded rejection result','second rebuild equals snapshot','unchanged after-state','probe/apply idempotence','accepted oracle'],
            'physical_heap_and_native_order_refinement_complete':False,'whole_D3_closed':False,'whole_snapshot_binding_closed':False,
            'prepared_correction':{'original_path':'lnf/lnf_inc_unionfind.py','path':CORRECTED,'sha256':sha((R/CORRECTED).read_bytes()),
                'patch_sha256':sha((F/'corrected/uf_rejection_v1/rollback.patch').read_bytes()),'status':'prepared_unapplied',
                'scope':'Shared pre-registration capture/restore on direct and fallback rejection; restores old DFS/row refs, UF items/links/ranks, loop data and scheduler; preserves old graph memberships, removes only fresh graph keys. Diagnostics remain counted.',
                'general_source_kernel_restoration_proof_complete':False},
            'review':'UF_REJECTION_SCOPE_REVIEW.md','residual':'General corrected capture/restore ordinary-heap binding for all fields and both return/raise modes; graph rollback and fresh-key domain; exact main caller scope, D3 legal history domains, D1/D2/configuration, accepted repair/caller correctness, totality/errors, physical alias/native/order/cost tasks.'}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');p.add_argument('--check',action='store_true');args=p.parse_args()
    product=products();data=(json.dumps(product,indent=2)+'\n').encode();path=F/'UF_REJECTION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data,'UF edition/kernel/correction binding differs'
    print('80 preceding bindings and preserved original edition passed;',len(product['proof_roots']),'kernel roots; correction separately bound and unapplied.')
if __name__=='__main__':main()
