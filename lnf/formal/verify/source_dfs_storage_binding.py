"""Bind ordinary fresh storage and literal timestamp effects needed by D3.

This checks source ASTs and freezes constructor/list/store provenance. The Lean
clock construction derives ownership from normal fresh object creation; it does
not assert a complete interleaved Tree/caller construction or physical allocator.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import textwrap
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
from source_dfs_hybrid_prefix_binding import HYBRID_TEMPLATE

TEMPLATES = {
    "Tree.__init__": '''
def __init__(self, root=1, init=None, pred_init=None, dict_pred_init=None, check_validity=False, use_depth=False):
  self.virtual_root = root; self.succ, self.pred = {root: []}, {root: None}
  if use_depth: self.level = {root: 0}
  self.check_validity = check_validity; self.use_depth = use_depth
  self.root_succ = []
  if not init is None:
    for x in range(1, len(init)+1):
      if x != root: self.add_node(x)
    for i, x in enumerate(init):
      for y in x: self.add_edge(i+1, y)
  elif not pred_init is None:
    for i, x in enumerate(pred_init):
      if i+1 == self.virtual_root: continue
      self.add_node(i+1)
    for i, x in enumerate(pred_init):
      if i+1 == self.virtual_root: continue
      self.add_edge(x, i+1)
  elif not dict_pred_init is None:
    for x in dict_pred_init:
      if x == self.virtual_root: continue
      self.add_node(x)
    for x in dict_pred_init:
      if x == self.virtual_root: continue
      self.add_edge(dict_pred_init[x], x)
''',
    "Tree.add_node": '''
def add_node(self, n):
  self.succ[n], self.pred[n] = [], self.virtual_root
  if self.use_depth: self.level[n] = self.level[self.virtual_root]+1
  self.succ[self.virtual_root].append(n)
  if self.check_validity: self.checkTreeValid()
''',
    "init_dfs": '''
def init_dfs(): root = 0; return graph.Tree(root), {root: [1,2]}, {1: root, 2: root}
''',
    "add_node_dfs": '''
def add_node_dfs(dfs_tree, dfs_int, dfs_revint, n):
  dfs_tree.add_node(n)
  dfs_tree.add_edge(dfs_tree.virtual_root, n)
  l = dfs_int[dfs_tree.virtual_root][1]
  dfs_int[n] = [l,l+1]; dfs_revint[l] = dfs_revint[l+1] = n
  dfs_int[dfs_tree.virtual_root][1] += 2; dfs_revint[dfs_int[dfs_tree.virtual_root][1]] = dfs_tree.virtual_root
''',
    "do_dfs": '''
def do_dfs(sources, succ, test_order=None):
  virtual_root = 0
  allsources = sources + list(filter(lambda x: not x in sources, succ))
  stack, t, visited = [(virtual_root, None)], 1, set()
  dfs_tree, dfs_int, dfs_revint = graph.Tree(virtual_root), {}, {}
  while len(stack) != 0:
    x, pre = stack.pop()
    if pre is None:
      visited.add(x)
      dfs_int[x] = [t, None]
      dfs_revint[t] = x
      t += 1
      pre = iter(succ[x] if x != virtual_root else allsources) if test_order is None else sorted(succ[x] if x != virtual_root else allsources, key=lambda y: test_order[y][0])
    for y in pre:
      if not y in visited:
        dfs_tree.add_node(y); dfs_tree.add_edge(x,y)
        stack.append((x,pre)); stack.append((y,None)); break
    else:
      dfs_int[x][1] = t
      dfs_revint[t] = x
      t += 1
  return dfs_tree, dfs_int, dfs_revint
''',
    "insHybridDFS": HYBRID_TEMPLATE,
}


def products():
    modules = {}
    for name, sha in FROZEN.items():
        data = (REPO/name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == sha, f"Frozen source changed: {name}")
        modules[name] = ast.parse(data)
    tree = next(n for n in modules['graph.py'].body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    functions = {n.name: n for n in modules['dfs.py'].body if isinstance(n, ast.FunctionDef)}
    nodes = {'Tree.'+n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    nodes.update(functions)
    insertion = functions['do_inc_add_edge_dfs']
    nodes['insHybridDFS'] = next(n for n in insertion.body if isinstance(n, ast.FunctionDef) and n.name == 'insHybridDFS')
    bound = {}
    for name, template in TEMPLATES.items():
        node = nodes[name]
        expected = ast.parse(textwrap.dedent(template)).body[0]
        require(ast.dump(node, include_attributes=False) == ast.dump(expected, include_attributes=False),
                f"Actual {name} differs from complete storage/control template")
        sites = sorted((n for n in ast.walk(node) if isinstance(n, (ast.List, ast.Dict, ast.ListComp))
                        or (isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'list')),
                       key=lambda n:(n.lineno,n.col_offset))
        bound[name] = {'ast_sha256':digest(node), 'lines':[node.lineno,node.end_lineno],
                       'complete_template':template,
                       'fresh_container_sites':[{'line':n.lineno, 'column':n.col_offset,
                           'kind':type(n).__name__, 'source':ast.unparse(n)} for n in sites]}
    hybrid = nodes['insHybridDFS']
    loop = hybrid.body[1]
    entry_assignments = loop.body[2].body[1].body
    exit_assignments = loop.body[3].body[0].body
    for index, statements in [(0,entry_assignments),(1,exit_assignments)]:
        expected = ast.parse(f'dfs_int[u][{index}] = ts; dfs_revint[ts] = u; ts += 1').body
        require(ast.dump(ast.Module(body=statements,type_ignores=[]),include_attributes=False) ==
                ast.dump(ast.Module(body=expected,type_ignores=[]),include_attributes=False),
                'Literal timestamp cell/reverse/increment effect changed')
    ci = insertion.body[-5]
    require(ast.dump(ci,include_attributes=False) ==
            ast.dump(ast.parse('ci = [dfs_int[x][1], dfs_int[y][1]]').body[0],include_attributes=False),
            'Insertion window is not the literal fresh copy')
    manifest = {
        'schema_version':1, 'claim_id':'red:inline:dfs_d3', 'source_sha256':FROZEN,
        'bound_functions':bound, 'fresh_window':{'line':ci.lineno,'source':ast.unparse(ci)},
        'role_sites':{
            'treeAttributes':'fresh Tree instance attributes; full object initialization still to be coupled',
            'childDictionary':'Tree.__init__ self.succ={root:[]}',
            'parentDictionary':'Tree.__init__ self.pred={root:None}',
            'levelDictionary':'Tree.__init__ optional self.level={root:0}',
            'childList(node)':'Tree.__init__ root [] and Tree.add_node self.succ[n]=[]',
            'rootChildren':'Tree.__init__ self.root_succ=[]',
            'intervalDictionary':'do_dfs {}, init_dfs {root:[1,2]}',
            'intervalList(node)':'do_dfs [t,None], add_node_dfs [l,l+1], init_dfs root [1,2]',
            'reverseDictionary':'do_dfs {}, init_dfs {1:root,2:root}',
            'privateStorage(token)':'fresh hybrid frames/stack, list(Tree.succ[u]), graph list/comprehension, and ci copy; full private write decoder remains'},
        'allocation_semantics':'Normal plain Python new list/dict/Tree storage has a fresh identity relative to all currently live objects. allocateOwned requires heap[address]=None and constructs both object and role, with all earlier owned objects framed. This is ordinary sequential source semantics, not allocator/ABI/GC/cost verification.',
        'kernel_results':[
            'StorageLive derived from an unowned starting heap through actual fresh allocations, list mutations and dictionary writes; all role separation derives from the SAME ownership function.',
            'Fresh list plus dictionary reference store derives stored pointer, role and exact list contents; no after-storage premise.',
            'Two fresh empty do_dfs dictionaries plus finite fresh interval list/reference stores construct TimestampStorage without an initial clock ownership certificate.',
            'Literal timestamp slot then reverse-dictionary assignment constructs produced heaps, carries TimestampStorage, and frames ALL current Tree-owned objects through arbitrary finite sequences.',
            'Parent read memory and ordered child pointer/list memory are constructed on the SAME produced timestamp heap from ordinary current owned representation.'],
        'residual_scope':'Complete Tree initialization/child-dictionary ownership and child-parent consistency through initial reparent writes; interleaved full do_dfs/add_node_dfs/restore histories; clock data-role and private frame decoding; actual LCA heap seek; graph clear/adopt target invariance and whole D3 normal suffix/non-adoption classification. No full D3, termination, physical allocation, cost or caller snapshot proof.'}
    return (json.dumps(manifest,indent=2)+'\n').encode()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--write',action='store_true');mode.add_argument('--check',action='store_true')
    args=parser.parse_args();path=FORMAL/'DFS_STORAGE_SOURCE_BINDING.json';data=products()
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'DFS storage provenance differs')
    print('DFS complete constructor/storage AST and literal timestamp binding passed')


if __name__=='__main__':main()
