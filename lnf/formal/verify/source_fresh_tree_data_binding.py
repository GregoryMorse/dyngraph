"""Bind actual default Tree node-method contents and exact domain boundary."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_fresh_node_keys_binding as preceding

MODULES = ['SourceNodePayloadPrimitives', 'SourceTreeNodeAddData',
           'SourceTreeNodeRemoveData', 'SourceFreshTreeNodeRecovery']
TEMPLATES = {
    'add_node': '''
def add_node(self, n):
    self.succ[n], self.pred[n] = [], self.virtual_root
    if self.use_depth: self.level[n] = self.level[self.virtual_root] + 1
    self.succ[self.virtual_root].append(n)
    if self.check_validity: self.checkTreeValid()
''',
    'remove_node': '''
def remove_node(self, n):
    if len(self.succ[n]) == 0 and self.pred[n] == self.virtual_root and not n in self.root_succ:
        del self.succ[n]; del self.pred[n]; self.succ[self.virtual_root].remove(n)
        if self.use_depth: del self.level[n]
    else: raise ValueError
    if self.check_validity: self.checkTreeValid()
''',
    'add_edge': '''
def add_edge(self, x, y, delay_redepth=False):
    if self.pred[y] != self.virtual_root: raise ValueError
    if x == self.virtual_root:
        self.root_succ.append(y)
        return
    self.succ[self.virtual_root].remove(y)
    self.succ[x].append(y); self.pred[y] = x
    if self.use_depth and not delay_redepth: self.level[y] = self.level[x] + 1; self.redepthSubTree(y)
    if self.check_validity: self.checkTreeValid()
''',
    'remove_edge': '''
def remove_edge(self, x, y, delay_redepth=False):
    if not y in self.succ[x]: raise ValueError
    if x == self.virtual_root:
        if y in self.root_succ: self.root_succ.remove(y)
    else: self.succ[self.virtual_root].append(y); self.succ[x].remove(y); self.pred[y] = self.virtual_root
    if self.use_depth and not delay_redepth: self.level[y] = self.level[self.virtual_root] + 1; self.redepthSubTree(y)
    if self.check_validity: self.checkTreeValid()
'''
}
FROZEN = {'graph.py': 'd619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd'}


def products():
    previous = (FORMAL / 'FRESH_NODE_KEYS_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous fresh-node key binding differs')
    raw = (REPO / 'graph.py').read_bytes()
    require(hashlib.sha256(raw).hexdigest() == FROZEN['graph.py'], 'Frozen Tree source differs')
    tree = next(n for n in ast.parse(raw).body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    methods = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    for name, template in TEMPLATES.items():
        require(digest(methods[name]) == digest(ast.parse(template).body[0]), 'Whole actual Tree method differs: ' + name)
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 13, 'Fresh Tree content root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 53,
        'checked_previous_fresh_node_keys_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': FROZEN, 'whole_Tree_templates': TEMPLATES,
        'whole_Tree_ast_sha256': {name: digest(methods[name]) for name in TEMPLATES},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Fresh registration precedes capture. Actual Tree method payload changes and their inverse are necessary for eventual original pre-registration caller recovery. This is a direct finite method/content dependency, no runtime layer.',
        'source_payload_effects': 'Actual current indexed child-row read, allocate/store/append and ordered delete/delete/root-child first-remove produce complete child data/key order and parent dictionary data/key order. Role-index separation proves row/root-list nonalias; type-derived frames protect other fields. No middle/after data/guard/frame/interface certificate.',
        'method_pair': 'Actual consecutive default Tree.add_node then normal Tree.remove_node restores original logical child contents/key order, complete parent dictionary object/contents/key order, root_succ array object and Tree attribute object. Ordinary BEFORE node absent from child/parent entries and key orders and root child list retained. Fresh node row can remain allocated. Normal remove run contains source empty-child, parent virtual-root and not-in-root_succ guard; guard existence for arbitrary inputs is not inferred.',
        'virtual_edges': 'Separate actual default virtual add-edge derives root_succ append; actual remove-edge with before appended list and ordinary old element absence derives first-erase cancellation. These roots are not composition of node pair and both virtual edges/clock tails/caller restore.',
        'constructor_history_binding': 'Actual joint constructor and supported whole insertion history derive operation-entry storage for sourceJointCallerConstructor_freshTreeMethods_data, without supplied current ownership interface. Original field references/payload/absence/order/root observations remain ordinary BEFORE inputs; not every legal reachable caller domain.',
        'domain': 'Finite successful normal logical plain integer values; default use_depth/check_validity False. Enabled depth/callback, implicit exception, arbitrary malformed/bool-int/custom/unowned-alias/concurrent and physical interpreter domains remain. Child views describe current row addresses and primitive effects support constructed storage; consecutive method theorem does not transport its payload across an intervening caller restore.',
        'actual_default_Tree_method_pair_content_inverse_proved': True,
        'constructor_history_derives_method_entry_metadata': True,
        'whole_block_after_guard_or_frame_assumed': False,
        'fresh_complete_DFS_Tree_clock_content_inverse_closed': False,
        'intervening_caller_restore_Tree_payload_composition_closed': False,
        'outer_guard_selection_two_endpoint_composition_closed': False,
        'original_preregistration_graph_membership_and_legal_domain_closed': False,
        'probe_apply_idempotence_assumed': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'FRESH_TREE_DATA_REVIEW.md reviews WHOLE D3/snapshot/source/domain before another dependency. Whole statuses/reviews partial, advance only entire proof/review. Both papers incomplete, Goal active/reducible first.',
        'next_scope': 'Complete actual DFS node clock-tail protection and Tree payload transport across caller restore/fresh rows; appended/shifted interval/reverse CONTENT inverse. Then outer guard CURRENT [a,b] repeated/two-node composition and original paired graph/LNF/key/order/root1/reachable/NoNil/Jungle/clock domain; accepted deletion dispatcher after repair/commit prefix. All other caller/bitwise/old-alias/native set-order/UF fallback/native/physical/error/existence/termination/math acceptance/D1/D2/configuration/repair/cost/refutation/correction clauses retained.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'FRESH_TREE_DATA_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Fresh Tree method/content/domain binding differs')
    print('Frozen complete Tree methods and53 prior bindings passed;13 roots matched;whole DFS/restore/clock/domain gaps partial')


if __name__ == '__main__':
    main()
