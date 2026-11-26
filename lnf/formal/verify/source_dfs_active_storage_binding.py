"""Bind literal insertion effects to maintained source history and D3 scope.

Current private owners are derived from reachable source memory; whole caller,
mutating tree deletion, native-domain and physical/configuration gaps remain.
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
from source_dfs_restore_binding import CALLERS
import source_dfs_rebuild_binding as preceding

MODULES = ['SourceDfsMaintainedPrivateFields', 'SourceDfsActiveTreeClockStorage',
           'SourceDfsActivePrivateStatements', 'SourceDfsActivePendingStorage',
           'SourceDfsActiveBodyStorage', 'SourceDfsActiveInsertionStorage', 'SourceDfsActiveStorageOuter']


def products():
    previous = (FORMAL / 'DFS_REBUILD_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete rebuild/domain binding differs')
    parsed = {}
    for path, expected in dict(FROZEN, **CALLERS).items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, 'Frozen source changed: ' + path)
        parsed[path] = ast.parse(data, filename=path)
    functions = {n.name: n for n in parsed['dfs.py'].body if isinstance(n, ast.FunctionDef)}
    insertion = functions['do_inc_add_edge_dfs']
    deletion = functions['do_dec_remove_edge_dfs']
    body_binding = json.loads((FORMAL / 'DFS_BODY_SOURCE_BINDING.json').read_text())
    require(digest(insertion) == body_binding['complete_insertion_ast_sha256'], 'WHOLE insertion AST differs')
    require(digest(deletion) == body_binding['complete_deletion_ast_sha256'], 'WHOLE preserved deletion AST differs')
    hybrid = insertion.body[2]
    require(hybrid.name == 'insHybridDFS', 'Actual insertion helper name differs')
    loop = hybrid.body[1]
    anchors = {'whole_literal_stack': hybrid.body[0], 'whole_while_body': loop,
               'header_frame': loop.body[0], 'header_node': loop.body[1],
               'pending_entry': loop.body[2], 'exit_pop_continue': loop.body[3],
               'selection': loop.body[4], 'private_index_increment': loop.body[5],
               'tree_graph_candidate_branches': loop.body[6],
               'whole_top_level_guard': insertion.body[3], 'actual_lca': insertion.body[4],
               'actual_window_rhs': insertion.body[5], 'actual_first_remove': insertion.body[6],
               'actual_first_add': insertion.body[7], 'actual_time': insertion.body[8], 'actual_call': insertion.body[9]}
    require(isinstance(loop.body[5], ast.AugAssign), 'Private frame increment differs')
    require(digest(loop.body[5].target) == digest(ast.parse('f["idx"] += 1').body[0].target), 'Increment receiver differs')
    require(isinstance(loop.body[2], ast.If), 'Actual pending entry differs')
    require(digest(loop.body[2].test) == digest(ast.parse('f["children"] is None', mode='eval').body), 'Pending None guard differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 51, 'Active source storage declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': CALLERS,
        'checked_previous_rebuild_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'whole_insertion_ast_sha256': digest(insertion), 'preserved_whole_deletion_ast_sha256': digest(deletion),
        'actual_source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in anchors.items()},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'private_fields': 'SourceMaintainedHistory extends existing actual primitive/whole restore traces with literal stringKeyWrite on source-allocated privateFrameRole0. Successful write derives typed attributes payload. Constructed frame owner is distinct from constructed Tree attribute owner despite SAME Object.attributes type; source write produces storage, entire Tree attribute object/absence/flags/pointers frame and all old dictionary types. No current owner/type/output interface certificate added.',
        'tree_clock_effects': 'Existing guarded Tree remove/add/optional integer level write footprints derive histories. Current level owner from actual constructed field read, type from successful write; no correct-depth output assumed. Literal mutable clear loops and reparent source arguments compose SAME produced heaps. TimestampHeapRun and OptionalTimestampRun derive slot/reverse histories from actual operation; no compiled clock history supplied. Existing default exact Tree method proofs and honest enabled/control gaps preserved.',
        'literal_private_statements': 'Existing visited/pop/fresh push/index increment/mode/children/window statements are extracted into actual primitive/private-write histories. Private frame receiver from current env f read, owner from current reachable stack memory; after visit/time/clear owner equality is derived, fresh graph/Tree copy allocation preserves old owner using constructed live storage. No after owner or desirable copied contents certificate.',
        'whole_pending_and_tail': 'Both complete pending Tree and graph-clear/copy/children branches derive histories; all FOUR initialized tails finish/pop/continue, excluded skip, Tree push and graph reparent/max/push derive histories. Current metadata at each step is PRODUCED by existing Reach projection, not an input packet for that future point. Actual body to phases embedding and impossible root-comprehension prefix are reused unchanged; no branch silently omitted.',
        'whole_insertion': 'Literal top-level visited/guard/LCA/window/reparent/time/call, fresh stack/body/actual while exit, early return AND active insertion derive SourceMaintainedHistory as OUTPUT from same literal source run. Before ordinary Jungle data derives different endpoints/actual attached parent/initial false mode and current callee memory. No assumed proper adoption/final forest/current-after interface/accepted oracle or compiled method history. Generic remaining primitive chunks do NOT establish complete caller exhaustiveness.',
        'source_seed_bridge': 'Both actual init_dfs and whole finite normal do_dfs rebuild plus extended source/private-write/full-restore history construct complete CURRENT next-call SourceOuterMemory from ordinary BEFORE graph/payload/Jungle/env reads. Graph universe chosen only at next call. Public actualInsertion wrappers append the literal insertion-produced history to constructor/history without supplied current owner/type/metadata/interface or desired AFTER configuration. Whole rebuild logical tuple/cursor erasure and sort permutation overapproximation remain explicit, not physical/stable-order claims.',
        'exact_scope': 'Existing normal native integer-labelled field/container model with fresh logical provenance, plain integer keys/child/clock data, integer/None parents, Boolean default flags, readonly helper/validation footprints and finite source execution. String-key private dicts use Object.attributes payload representation already present. No new CPython allocator/ABI/GC/GIL/compiler layer or full interpreter/configuration/termination/cost equality claimed. Arbitrary Bool/int/custom callbacks/foreign subclass and required native creation/representation-domain acceptance remain reviewed residuals.',
        'whole_D3_review': 'DFS_ACTIVE_STORAGE_REVIEW.md reviews WHOLE D3 before further layers. Literal INSERTION source-to-maintained history gap CLOSED in current explicit normal domain. WHOLE row remains partial: actual mutating TREE-deletion chronological storage/source embedding, full selected caller/predecessor/setdefault/node-LNF/rejection paths and entire native representation/domain acceptance. Existing non-tree guard/every-old-field deletion frame remains unchanged and proved; no arbitrary deletion suffix now declared refined.',
        'next_scope': 'NEXT finite necessary actual mutating tree-deletion storage/control projection and exact whole backend/caller/domain review. Then snapshot_binding full contents/iteration/identities/aliases/every rejection/graph-new-node rollback, no probe/apply idempotence, then D1/D2 and repair/caller. Preserve all original proof/axiom/counterexample/correction/retraction/source/checker/resource/physical/sort/cost/exception/termination gaps. Both papers incomplete; Goal active, reducible first; statuses advance only whole scopes proved/reviewed.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_ACTIVE_STORAGE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Literal insertion/private effect/whole D3 scope binding differs')
    print('WHOLE frozen insertion/retained deletion and actual private/control/source anchors matched;26 prior bindings and explicit maintained-history domain passed')


if __name__ == '__main__':
    main()
