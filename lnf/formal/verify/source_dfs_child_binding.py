"""Bind D3's owned child/reparent/clock bridge to unchanged complete source ASTs.

Whole D3 remains partial. This records constructor RHS/list-pointer provenance,
all guarded Tree write branches, read-only validation, and the exact literal
clock writes. It neither weakens the original checker nor claims full caller,
private-stack, constructor-attribute or physical runtime refinement.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
from source_dfs_d3_binding import FORMAL, FROZEN, require
import source_dfs_storage_binding as storage
import source_dfs_tree_writes_binding as writes


def products():
    checked = {}
    for filename, producer in [('DFS_STORAGE_SOURCE_BINDING.json', storage.products),
                               ('DFS_TREE_WRITES_SOURCE_BINDING.json', writes.products)]:
        expected = producer()
        actual = (FORMAL/filename).read_bytes()
        require(actual == expected, f'Existing complete source binding differs: {filename}')
        checked[filename] = hashlib.sha256(actual).hexdigest()
    manifest = {
        'schema_version':1, 'claim_id':'red:inline:dfs_d3', 'source_sha256':FROZEN,
        'checked_complete_ast_bindings':checked,
        'source_clauses':{
            'Tree.__init__ successor RHS':'{root: []} creates a fresh list followed by a fresh dictionary holding that reference; RootChildDictionaryRun derives all registered key/cell types and roles.',
            'Tree.add_node list/reference store':'self.succ[n]=[] is fresh list creation plus actual dictionary reference store. Registry induction also covers normal list mutation, other dictionary writes and fresh allocations.',
            'Tree.remove_edge virtual':'retain membership and root guards; optionally erase y from root_succ, with no Tree.succ list or parent change.',
            'Tree.remove_edge real':'append y to succ[root], erase the FIRST y from succ[x], then assign pred[y]=root; all referenced cells derive from actual attribute/dictionary reads.',
            'Tree.add_edge virtual':'retain pred[y]==root guard; append root_succ then return, with no Tree.succ list change.',
            'Tree.add_edge real':'erase the FIRST y from succ[root], append y to succ[x], then assign pred[y]=x; current child view is reconstructed on each produced heap.',
            'optional level/validation suffix':'all finite integer level writes included; source checkTreeValid is read-only. No correct depth, normal termination or successful validator output is assumed.',
            'do_inc_add_edge_dfs initial calls':'actual remove(pred[y],y) then add(x,y), on the same intermediate heap; parent results from prior audited module and child/clock results from this batch are compatible.',
            'hybrid timestamps':'literal checked slot assignment and reverse dictionary assignment preserve the reconstructed Tree view; source conditional guards/order/increments are retained in existing complete hybrid AST binding.'},
        'kernel_results':[
            'Explicit successor dictionary object type, injective source labels, fresh role separation and exact ordered child arrays form the CURRENT representation input, not a correct after-state.',
            'Root RHS plus finite normal new-child stores/list mutations/other dictionary writes/fresh allocations derives current successor-cell roles/types from an unowned heap, without an initial ownership certificate.',
            'Actual append/remove/dictionary/optional-level operations derive their ordered child views, including both root branches and all guard/read dependencies.',
            'Current duplicate-free child lists and current child/parent consistency imply those properties after exact remove/add list transforms. First-occurrence remove is retained.',
            'Tree calls frame every owned non-Tree object, thereby constructing clock storage on the same attached heap. Subsequent literal timestamps frame the constructed child view.',
            'Existing TreeChildrenMemory and TreeChildrenOwnership views are constructed from the new current ChildMemory; no correct after-view is provided as input.'],
        'ordinary_inputs':'Plain normal integer-node/list/dictionary source semantics; current represented jungle/Tree; injective labels; current actual field/cell/list reads; current unique and child/parent-consistent lists; current root_succ/pred/optional-level pointer ownership. The current constructor RHS registry is derived; full instance attribute initialization and enclosing caller/restore history are not newly derived.',
        'residual_scope':'Complete Tree attribute initialization/interleaved history and current field-owner binding; joint heap/encoded logical-child decoder and actual private stack/clock coupling; actual LCA heap collect/seek binding; graph-search-x exclusion and actual clear/adopt target/incoming-list invariant; normal suffix/non-adoption classification and full D3 integration; later snapshot/restore, D1/D2 and repair/caller scopes. No full D3, normal termination, rollback, physical allocator/ABI/GC/GIL/compiler or cost completion.'}
    return (json.dumps(manifest,indent=2)+'\n').encode()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group();mode.add_argument('--write',action='store_true');mode.add_argument('--check',action='store_true')
    args=parser.parse_args();path=FORMAL/'DFS_CHILD_SOURCE_BINDING.json';data=products()
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'D3 child/clock source provenance differs')
    print('DFS constructor RHS, guarded Tree write and literal timestamp complete AST binding passed')


if __name__=='__main__':main()
