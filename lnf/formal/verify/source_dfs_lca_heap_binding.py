"""Bind D3's actual LCA and heap/decoded-stack prefix to unchanged complete ASTs.

This is the ordinary source heap/data-role bridge. Full private dictionary-field
and clock projection, constructor/caller history and later graph clear/adopt
remain explicit; no whole D3 or physical runtime completion is asserted.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
from source_dfs_d3_binding import FORMAL, FROZEN, require
import source_dfs_adoption_binding as adoption
import source_dfs_child_binding as child


def products():
    checked = {}
    for name, producer in [('DFS_ADOPTION_SOURCE_BINDING.json', adoption.products),
                           ('DFS_CHILD_SOURCE_BINDING.json', child.products)]:
        expected=producer();actual=(FORMAL/name).read_bytes()
        require(actual==expected, f'Existing complete AST binding differs: {name}')
        checked[name]=hashlib.sha256(actual).hexdigest()
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','source_sha256':FROZEN,
        'checked_complete_ast_bindings':checked,
        'literal_lca_semantics':{
            'path=set()':'Private membership set represented by insertion trace; no iteration order, set byte layout or cost claim.',
            'collect':'while y is not None: add current y, read actual self.pred attribute and current dictionary key, then continue at returned value; None is never added.',
            'seek_member':'Test membership before any virtual_root read; if present stop and return the current x.',
            'seek_root':'Only after membership is false read self.virtual_root; equal root stops, otherwise actual self.pred attribute/dictionary read advances x.',
            'returned_root':'Actual normal heap execution yields a decoded node and abstract collect/seek runs as OUTPUTS. Jungle old-event rank proves normal helper execution exists; no correct/minimal LCA answer is an input.'},
        'literal_heap_prefix':{
            'entry':'Actual current entry timestamp reads; literal optional slot/reverse write and ts increment in record control; actual parent-walk guard on the produced heap; fresh list(Tree.succ[u]) copy; derive copied node-list equality from actual field/dictionary/array reads.',
            'finish':'Actual initialized snapshot array/length and exit timestamp read; literal optional slot/reverse write then pop/continue.',
            'select':'Read copied array at OLD index on the actual heap; encoded integer node selection is decoded injectively; then increment SAME parent frame before either branch.',
            'tree_skip_push':'Literal overlap/not-visited guard or its complement; candidate pre/post reads match current control data; skip retains advanced parent, push creates pending child and buffer=None.',
            'reachable_prefix':'Step/run induction carries current actual hierarchy, ownership liveness and clock storage; derives existing logical stack execution rather than supplying a correct path/visited certificate.',
            'first_graph':'Actual true ancestor read after literal entry timestamps decodes to logical guard. Combined actual LCA + SAME initial remove/add + reachable prefix derives endpoint=y and earlier visited x.'},
        'ordinary_inputs':'Current represented jungle and typed owned child lists, duplicate-free/child-parent-consistent current lists, current source field-pointer ownership, actual normal primitive/function read/write traces and explicit current scalar/snapshot reads. These are before-state representation/control inputs, never desired after-state or correct result certificates.',
        'exact_kernel_scope':'Ordinary backend heap and literal private-record data-role control, with fresh copied snapshot arrays in the heap. Source clock reads used by each branch are explicit. Complete private dict-field/buffer-reference projection and whole clock-pre/post/reverse/time/window representation through all steps are not newly proved. Initial clock/record call-site construction and full Python interpreter/compiler refinement are not claimed.',
        'residual_scope':'Bind whole private frame/visited/buffer/clock projection and complete instance-field/current-owner/enclosing constructor/restore history; later graph-mode-x exclusion and actual clear/adopt target/incoming-list invariant; normal suffix/non-adoption classification and complete D3 integration. Next snapshot/restore, D1/D2 and repair/caller correctness. No physical allocator/ABI/GC/GIL/compiler, cost, full final-jungle or whole-paper completion.'
    },indent=2)+'\n').encode()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group();mode.add_argument('--write',action='store_true');mode.add_argument('--check',action='store_true')
    args=parser.parse_args();path=FORMAL/'DFS_LCA_HEAP_SOURCE_BINDING.json';data=products()
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'D3 LCA/heap-prefix provenance differs')
    print('DFS complete LCA/parent helper and heap-copy/stack-prefix AST binding passed')


if __name__=='__main__':main()
