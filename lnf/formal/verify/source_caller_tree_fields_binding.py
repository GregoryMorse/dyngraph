"""Bind exact Tree attributes through actual constructor and complete calls."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_deletion_caller_binding as preceding
from source_joint_caller_constructor_binding import DFS_INIT_TEMPLATE, DFS_ROOT_TEMPLATE
from source_lnf_state_binding import STATE_TEMPLATE
MODULES = ['SourceCallerTreeAttributeFrames', 'SourceCallerConstructorAttributes', 'SourceCallerCompleteAttributeFrames', 'SourceCallerDefaultFieldHistory']
TREE_INIT_TEMPLATE = 'def __init__(self, root=1, init=None, pred_init=None, dict_pred_init=None, check_validity=False, use_depth=False):\r\n    self.virtual_root = root; self.succ, self.pred = {root: []}, {root: None}\r\n    if use_depth: self.level = {root: 0}\r\n    self.check_validity = check_validity; self.use_depth = use_depth\r\n    self.root_succ = []\r\n    if not init is None:\r\n      for x in range(1, len(init)+1):\r\n        if x != root: self.add_node(x)\r\n      for i, x in enumerate(init):\r\n        for y in x: self.add_edge(i + 1, y)\r\n    elif not pred_init is None:\r\n      for i, x in enumerate(pred_init):\r\n        if i + 1 == self.virtual_root: continue\r\n        self.add_node(i + 1)\r\n      for i, x in enumerate(pred_init):\r\n        if i + 1 == self.virtual_root: continue\r\n        self.add_edge(x, i + 1)\r\n    elif not dict_pred_init is None:\r\n      for x in dict_pred_init:\r\n        if x == self.virtual_root: continue\r\n        self.add_node(x)\r\n      for x in dict_pred_init:\r\n        if x == self.virtual_root: continue\r\n        self.add_edge(dict_pred_init[x], x)'
TEMPLATE_COMMIT = '7f21f75317f1c378065c8077dcc6d48a9f5d0077'


def products():
    previous = (FORMAL / 'DELETION_CALLER_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete deletion caller binding differs')
    frozen = json.loads(previous)['frozen_sources']
    frozen = {**frozen, 'graph.py': 'd619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd'}
    sources = {p: (REPO / p).read_bytes() for p in frozen}
    for path, raw in sources.items():
        require(hashlib.sha256(raw).hexdigest() == frozen[path], 'Frozen source differs: ' + path)
    cls = next(n for n in ast.parse(sources['graph.py']).body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    actual = next(n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == '__init__')
    require(digest(actual) == digest(ast.parse(TREE_INIT_TEMPLATE).body[0]), 'Whole immutable Tree constructor differs')
    functions = {}
    for path in ['dfs.py', 'lnf/lnf_verify.py']:
        functions.update({n.name: n for n in ast.parse(sources[path]).body if isinstance(n, ast.FunctionDef)})
    templates = {'init_dfs': DFS_INIT_TEMPLATE, 'init_dfs_with_root': DFS_ROOT_TEMPLATE, '_red_seq_state': STATE_TEMPLATE}
    hashes = {}
    for name, template in templates.items():
        require(digest(functions[name]) == digest(ast.parse(template).body[0]), 'Actual caller constructor differs: ' + name)
        hashes[name] = digest(functions[name])
    roots = []
    for module in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (module + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + n for n in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 20, 'Constructor/full-call field root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_claim_id': 'red:inline:snapshot_binding',
        'preceding_binding_count': 68, 'checked_previous_complete_deletion_caller_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': frozen, 'independent_template_commit': TEMPLATE_COMMIT,
        'whole_tree_init_template': TREE_INIT_TEMPLATE, 'whole_tree_init_ast_sha256': digest(actual),
        'whole_constructor_templates': templates, 'whole_constructor_ast_sha256': hashes,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Current SourceOuterReads contains exact child/parent/root/optional-level observations. Ordinary storage owner metadata does not imply their literal values or absence. Actual constructor plus complete source calls must derive these reads. Reuse literal heap mutation/field frames; no runtime layer.',
        'constructor': 'Default init_dfs Tree(root0) actual constructor attributes, source root/node/clock updates and d tuple precede LNF/root/l tuple, both graph literal allocations and outer tuple. Direct typed mutation frames derive exact attributes without a dummy graph or before/after ownership certificate.',
        'complete_calls': 'Actual registration and cleanup pair graph operations, full DFS node/clock writes and LNF writes; complete insertion normal/rejected/applyError/diagnostic and deletion accepted/root-parameter cleanup/own restore/reinsert/crosscheck/diagnostic derive exact Tree attribute object frame. Actual child/parent/root-list/clock CONTENTS can change and are not framed by this theorem.',
        'derived_current_fields': 'SAME actual constructor plus ONLY complete root1 insertion/deletion calls derives exact constructorAttributes layout0/checkFalse/depthFalse with preserved object/order. Every actual attribute read derives; current succ/pred/root_succ references, virtual_root0, check_validity=false, use_depth=false, level absence and all other absent fields. Optional level typing follows actual absence; no forged optional dictionary.',
        'scope': 'Default root1 caller histories and their finite source normal/explicit error domains. Generic constructor attributes result permits arbitrary real root argument but does not assert valid Jungle for root0. Broader nonempty/optional/custom caller initializers retain prior exact qualifications. No total existence/termination/implicit error/interpreter/driver continuation theorem.',
        'SourceOuterReads_discharged': ['childField', 'parentField', 'rootRead', 'levelTyped'],
        'layout_qualification': 'Actual callee tree/children/parent addresses match derived constructor references; encoded virtual-root label is0. Environment/endpoint bindings are ordinary source inputs. No imaginary mutable child-row identity is inferred after restore.',
        'SourceOuterReads_semantic_residual': ['childCells', 'childValues', 'parentReads', 'parentTyped', 'consistent', 'unique', 'rootNil', 'intervalCells', 'intervalValues', 'reverseTyped', 'reverseRead', 'nilOnlyRoot', 'bindings'],
        'other_residual': 'Normal GraphInputReads exact enumeration/real-child and Jungle parent/pre/post correspondence, legal reachable histories and fresh/incoming-nonisolation domains; D1/D2/configuration/repair/caller math, cache/selector/shortcut refutations/corrections, old-row/detached-alias/bitwise/native order/UF/native physical/error/existence/termination/cost/evidence/irreducible scopes preserved.',
        'actual_constructor_complete_calls_derive_exact_current_Tree_attribute_object_and_all_reads': True,
        'desired_current_after_field_flag_absence_owner_frame_state_or_oracle_certificate_assumed': False,
        'child_parent_root_list_clock_contents_unchanged_by_complete_calls_claimed': False,
        'unrestricted_primitive_history_or_dummy_graph_used': False,
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed': False,
        'full_native_physical_interpreter_source_cost_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'CALLER_TREE_FIELDS_REVIEW.md reviews literal paper D3 and every SourceOuterReads requirement before further dependency; whole statuses may advance only entire scope/proof/review. Both papers incomplete and Goal active/reducible first.',
        'next_scope': 'Derive current parent dictionary typing/no-None-key/root data from constructor/complete actual operations; then exact child-parent consistency/unique/nil root and interval/reverse/Jungle normal inputs. Whole D3/snapshot review, then D1/D2/configuration/repair/caller correctness.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args(); data = products(); path = FORMAL / 'CALLER_TREE_FIELDS_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Exact constructor/current field binding differs')
    print('Immutable7f21 Tree constructor and whole caller templates/68 prior bindings passed;20 field-history roots matched;whole scopes partial')


if __name__ == '__main__':
    main()
