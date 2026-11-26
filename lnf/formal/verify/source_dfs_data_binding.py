"""Review exact constructor data/type clauses and the remaining whole-D3 domain.

Frozen manual source translations and reviewed conditional kernel models do
not establish arbitrary maintained Python histories or full restoration.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_joint_binding as preceding

MODULES = ['SourceDfsConstructorData', 'SourceDfsConstructorPayload', 'SourceDfsConstructorHistory',
           'SourceDfsConstructorTypes', 'SourceDfsConstructorOuter']
CALLERS = preceding.CALLERS


def products():
    previous = (FORMAL / 'DFS_JOINT_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous joint constructor/history binding differs')
    graph = ast.parse((REPO / 'graph.py').read_bytes())
    tree = next(n for n in graph.body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    constructor = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == '__init__')
    require([a.arg for a in constructor.args.args[-2:]] == ['check_validity', 'use_depth'], 'Constructor flag arguments differ')
    require([ast.literal_eval(v) for v in constructor.args.defaults[-2:]] == [False, False], 'Actual default flags differ')
    dfs = ast.parse((REPO / 'dfs.py').read_bytes())
    functions = {n.name: n for n in dfs.body if isinstance(n, ast.FunctionDef)}
    anchors = [('constructor_root', constructor.body[0]), ('constructor_child_parent_rhs', constructor.body[1]),
               ('optional_level', constructor.body[2]), ('check_flag', constructor.body[3]), ('depth_flag', constructor.body[4]),
               ('separate_root_list', constructor.body[5]), ('optional_initializer_loops', constructor.body[6]),
               ('init_dfs_literal_nonempty_clock', functions['init_dfs']), ('do_dfs_empty_seed', functions['do_dfs'].body[3])]
    caller_asts = {}
    reference_bodies = None
    for path, expected in CALLERS.items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, 'Frozen caller changed: ' + path)
        module = ast.parse(data)
        prefix = '' if path == 'lnf/lnf_verify.py' else '_'
        snapshot = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == prefix + 'snapshot_dfs')
        restore = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == prefix + 'restore_dfs')
        bodies = [digest(ast.Module(body=f.body, type_ignores=[])) for f in [snapshot, restore]]
        if reference_bodies is None:
            reference_bodies = bodies
        require(bodies == reference_bodies, 'The three concrete DFS snapshot/restore bodies differ')
        caller_asts[path] = {'snapshot_ast_sha256': digest(snapshot), 'restore_ast_sha256': digest(restore),
                             'snapshot_body_ast_sha256': bodies[0], 'restore_body_ast_sha256': bodies[1],
                             'restore_copy_comprehensions_evaluated_before_bulk_update': True}
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots.extend('LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M))
    require(len(roots) == len(set(roots)), 'Duplicate new declaration')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': CALLERS, 'checked_previous_joint_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'source_anchors': {name: {'lines': [n.lineno, n.end_lineno], 'ast_sha256': digest(n)} for name, n in anchors},
        'caller_ast_review': caller_asts,
        'lean_module_sha256': {name: hashlib.sha256((FORMAL / 'LNF/Reducible' / (name + '.lean')).read_bytes()).hexdigest() for name in MODULES},
        'proof_roots': roots,
        'attribute_data': 'sourceTreeConstructor_attributes constructs the EXACT attribute map from successful fresh self, fresh RHS objects and actual attribute assignments. sourceTreeConstructor_attributeRead/scalars/pointerReads/otherAbsent derive actual virtual_root, check_validity, use_depth, succ/pred/root_succ/optional-level references and every other absent field. Disabled depth leaves level ABSENT, not a fabricated None-valued or referenced field. Attribute order remains existential here; exact final field object/order invariance is derived through the history frame.',
        'container_data': 'ConstructorPayloadFrame is derived by successful fresh allocation or actual attribute assignment and actual object-type exclusion, requiring no ownership/separation certificate. Actual root child list/dictionary, parent dictionary, separate root_succ list and enabled level dictionary payloads are outputs of sourceTreeConstructor_payloads. sourceTreeConstructor_levelTyped follows from exact enabled root:0 or disabled absence. Only the EMPTY constructor prefix is asserted; optional initializer loops are still unembedded.',
        'history_data': 'jointBackendHistory_attributeObjectFrame preserves the EXACT whole old attribute object through every supported allocation/store/copy/array/clear/auxiliary-dictionary step, from before object type alone. sourceBackendSeed_attributes and history attributes/read/scalars derive root/flags/pointers/absence from actual seed+history; they are not supplied current observations. Mutable child/parent/clock payloads are NOT asserted unchanged or correct by this history.',
        'history_types': 'dictionaryType operations and jointBackendHistory_dictionaryType derive that any old typed dictionary remains a dictionary through supported normal operations, with arbitrary produced contents/order allowed. Actual constructor parent dictionary and fresh clock reverse dictionary give sourceBackendSeed/History_dictionaryTypes. No current parent/reverse typing certificate is an input. Disabled depth constructs vacuous LevelDictionaryTyped from actual level absence; enabled history NoNil content requires actual integer writes/correct snapshot data and is not derived from arbitrary dictionary replacements.',
        'outer_bridge': 'sourceDefaultBackendHistory_outerMemory constructs COMPLETE SourceOuterMemory for actual depth=false constructor/history from ordinary BEFORE child/parent/interval/reverse payload reads, current Jungle consistency/uniqueness/root facts and source environment bindings. Root/scalar/pointer/absence, parent/reverse typing, live and ownership/interface are all derived. No SourceOuterReads/SourceOuterMemory or desired AFTER configuration is an input to this theorem. Existing general depth-enabled outer bridge remains conditional on its explicit ordinary current level/type observations; whole-D3 scope is not narrowed to defaults.',
        'supplementary_validation': 'The user-provided .lake/checkin_binding_audit.py was run on immutable 7f21 in Python3.9 with same capped cgroup, swap0 and extra256MiB address-space limit. Initial nested bwrap failed before any source binding check; prior JSON retained. User-updated helper inherits the existing sandbox/network restrictions, makes snapshot files readonly, and checks source/claim hashes before/after; rerun passed all17 unchanged bindings. Frozen sources/templates are authoritative; cross-version Python3.14 AST serializations are not silently substituted for Python3.9 hashes.',
        'exact_whole_D3_review': 'DFS_DATA_REVIEW.md records exact D3 statement, actual > and != guards, completed literal run coverage, boundary/alias/field/clock scopes, ordinary BEFORE preconditions and full versus conditional proof evidence. Current verdict remains PARTIAL: actual full maintained-history/domain binding and complete restore sequencing are not proved. No extra physical layer or weakened status is introduced.',
        'residual_scope': 'NEXT ONLY necessary constructor/restore SourceOuterMemory bridge work, then repeat exact whole-D3 statement/domain acceptance before adding further layers. Concrete remaining mismatch: Python clear -> COMPLETE temporary copy dictionary comprehension -> bulk update is not literally the immediate per-cell target copy/store history; prove the actual temporary dictionary and bulk-update role/type projection without desired after-storage. Embed init_dfs actual nonempty clock RHS ordering (current empty do_dfs seed is not that trace), actual node/key deletions and graph payload updates where needed for the maintained domain; enabled depth integer writes/restore preserve NoNil. Keep ordinary before Jungle/payload preconditions distinct from full D1 correctness. Whole-D3 status can advance only after entire scope is proved/reviewed. Then snapshot_binding (complete contents/all rejection directions/graph+DFS identity), D1/D2 and repair/caller. All prior proofs, originals, counterexamples, corrected-edition provenance/retractions/checkers/limits and honest physical/cost/exception/termination gaps preserved. Both papers incomplete; Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_DATA_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 constructor data/type/whole-domain review differs')
    print('Frozen constructor/default flags, three identical restore bodies, eighteen prior bindings and D3 data/type scope passed')


if __name__ == '__main__':
    main()
