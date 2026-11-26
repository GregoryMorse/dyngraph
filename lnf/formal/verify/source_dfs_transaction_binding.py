"""Bind repeated literal DFS restores and the current all-field D3 bridge.

Full source-method/caller exhaustiveness is a reviewed residual. This checker
does not replace any original checker, proof/resource guard or prior binding.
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
import source_dfs_init_binding as preceding
import source_dfs_restore_binding as restore_binding

MODULES = ['SourceDfsMaintainedRestoreCopies', 'SourceDfsMaintainedRestoreRun',
           'SourceDfsTransactionHistory', 'SourceDfsTransactionOuter', 'SourceDfsTransactionFrame']


def products():
    previous = (FORMAL / 'DFS_INIT_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous literal init/domain binding differs')
    parsed = {}
    for path, sha in dict(FROZEN, **restore_binding.CALLERS).items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == sha, 'Frozen source changed: ' + path)
        parsed[path] = ast.parse(data, filename=path)
    functions = {n.name: n for n in parsed['dfs.py'].body if isinstance(n, ast.FunctionDef)}
    constructor_sites = {}
    for name, root in [('init_dfs', 'root'), ('do_dfs', 'virtual_root')]:
        sites = [n for n in ast.walk(functions[name]) if isinstance(n, ast.Call)
                 and isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name)
                 and n.func.value.id == 'graph' and n.func.attr == 'Tree']
        require(len(sites) == 1, 'Actual ' + name + ' constructor count differs')
        site = sites[0]
        require(not site.keywords and len(site.args) == 1 and isinstance(site.args[0], ast.Name)
                and site.args[0].id == root, 'Actual root-only/default Tree binding differs')
        constructor_sites[name] = {'lines': [site.lineno, site.end_lineno], 'ast_sha256': digest(site),
                                  'default_init_pred_dict_none': True, 'default_check_and_depth_false': True}
    tree = next(n for n in parsed['graph.py'].body if isinstance(n, ast.ClassDef) and n.name == 'Tree')
    ctor = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == '__init__')
    require([arg.arg for arg in ctor.args.args] == ['self', 'root', 'init', 'pred_init', 'dict_pred_init', 'check_validity', 'use_depth'], 'Tree constructor parameters differ')
    require([digest(n) for n in ctor.args.defaults] == [digest(n) for n in ast.parse('f(1,None,None,None,False,False)').body[0].value.args], 'Actual constructor defaults differ')
    template = ast.parse(restore_binding.RESTORE_TEMPLATE).body[0]
    restore_hash = digest(ast.Module(body=template.body, type_ignores=[]))
    caller_restores = {}
    caller_creation_sites = {}
    for path in restore_binding.CALLERS:
        prefix = '' if path == 'lnf/lnf_verify.py' else '_'
        restore = next(n for n in parsed[path].body if isinstance(n, ast.FunctionDef) and n.name == prefix + 'restore_dfs')
        require(digest(ast.Module(body=restore.body, type_ignores=[])) == restore_hash, 'All-six-field restore template differs')
        caller_restores[path] = {'lines': [restore.lineno, restore.end_lineno], 'body_ast_sha256': restore_hash,
                                'function_ast_sha256': digest(restore)}
        calls = []
        def walk(node, context):
            if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                context = context + [node.name]
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                if node.func.value.id in {'dfs', '_dfs'} and node.func.attr in {'init_dfs', 'do_dfs'}:
                    calls.append({'context': '.'.join(context), 'lines': [node.lineno, node.end_lineno],
                                  'function': node.func.value.id + '.' + node.func.attr, 'ast_sha256': digest(node)})
            for child in ast.iter_child_nodes(node):
                walk(child, context)
        walk(parsed[path], [])
        caller_creation_sites[path] = sorted(calls, key=lambda c: c['lines'])
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + n for n in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M)]
    require(len(roots) == len(set(roots)), 'Duplicate new root')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': restore_binding.CALLERS,
        'checked_previous_init_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'literal_restore_template': restore_binding.RESTORE_TEMPLATE,
        'literal_restore_body_ast_sha256': restore_hash, 'caller_restore_binding': caller_restores,
        'actual_root_only_constructor_sites': constructor_sites,
        'actual_constructor_defaults_ast_sha256': [digest(n) for n in ctor.args.defaults],
        'caller_init_rebuild_sites': caller_creation_sites,
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'literal_restore_all_keys': 'sourceDfsRestore_maintained derives BackendStorageCore AND GraphCellRegistry for ALL actual integer keys through literal clear -> COMPLETE temporary copy comprehension -> bulk update, parent shallow restore, root slice assignment, optional level, interval complete copy, reverse shallow restore. No graph N/payload/currentGraphReads or after-registry/interface certificate is needed at any restore. Actual field reads and the constructed core derive parent/level/reverse receiver ownership. No old snapshot-content equality is assumed.',
        'temporary_comprehension': 'Fresh temporary role7 and copied list roles are produced by successful allocation. Every current item/list read supplies the actual source copy payload. Produced ArrayCellRegistry supplies actual target update roles, while logical type/role separation frames the whole graph registry. Current temp/core/graph registries are outputs of preceding steps; arbitrary source references and normal completed copy operations are allowed.',
        'repeated_history': 'SourceBackendTransactionHistory alternates finite supported normal primitive histories and WHOLE literal restores on SAME produced heaps, arbitrarily many times. sourceBackendTransactions_projection derives maintained core/all-key registry at every completion; attributeFrame preserves ENTIRE old Tree attribute object/order and dictionaryType derives every old dictionary remains a dictionary. Source-level method/control exhaustion and correct transaction verdict/content are not assumed or inferred from this relation.',
        'current_interfaces': 'sourceInitTransactions_outerMemory and sourceEmptySeedTransactions_outerMemory start respectively from literal init_dfs or actual empty do_dfs constructor/clock seed on the ordinary initial graph heap with derived erased annotation. They derive the COMPLETE next-call interface from repeated supported transactions plus ordinary CURRENT BEFORE-call graph/payload/Jungle/env reads. Graph domain and successors are decoded ONLY there; no graph view is supplied before intermediate restores and no current owner/live/interface/scalar/pointer/type or desired after configuration/snapshot certificate is an input.',
        'actual_default_flags': 'Both actual production initializer constructor sites call graph.Tree with exactly the root positional argument and no keywords. Tree defaults are AST-checked None/None/None/False/False. Kernel roots derive use_depth=False, check_validity=False and level ABSENCE through the supported repeated histories. sourceOptionalLevelRestore_absent/sourceDfsRestore_absentLevel derive that any completed literal restore with an absent current level field must have snapshot.level=None and skip that optional field. This closes the default-path optional branch from actual observations, not a correct snapshot premise. General enabled/custom initializer scope is retained pending exact whole-domain acceptance; these static sites alone do not prove every caller trace exhaustive.',
        'all_field_D3': 'sourceInitTransactions_nonAdopting_allFields applies the actual normal insertion guard/startup/body/exit theorem to the internally constructed interface. Non-adoption is the actual FINAL pred[y]!=x read, not unchanged after data. sourceInitTransactions_nonTree_allFields proves the actual deletion guard excludes an ARBITRARY suffix. Both frame EVERY old object, each Tree field and every old subscript/interval/reverse/extra key/absence/alias. Their supported-history/current BEFORE normal domain remains explicit.',
        'whole_D3_review': 'DFS_TRANSACTION_REVIEW.md repeats exact statement/domain review BEFORE further layers. Named repeated-restore all-key/core provenance and next-call bridge gaps are closed. Whole D3 remains PARTIAL because exact actual method/control traces, constructor/rebuild and maintained domain must pass final source acceptance; generic primitive/transaction histories are not exhaustion proofs. Statuses may advance when WHOLE scope is proved and reviewed.',
        'residual_scope': 'NEXT necessary actual source-level Tree/DFS node/edge/rebuild and graph membership operation annotation/control embedding, exact caller creation/domain acceptance and enabled/custom initializer relevance or full data/NoNil proof if required. Do not add irrelevant runtime layers. Full snapshot contents/copy iteration/identities/aliases/every rejection/graph-new-node rollback and caller correctness remain snapshot_binding NEXT after D3, then D1/D2 and repair/caller. No probe/apply idempotence assumption. Ordinary BEFORE Jungle/payload conditions are not full D1 correctness; exception/termination, physical/cost, all old proofs/counterexamples/corrections/retractions/source/checker/resource guards preserved. Both papers incomplete; full Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_TRANSACTION_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Literal repeated restore/current D3 scope binding differs')
    print('All three literal restore bodies and actual constructor defaults matched; twenty-one prior bindings and repeated all-key D3 provenance scope passed')


if __name__ == '__main__':
    main()
