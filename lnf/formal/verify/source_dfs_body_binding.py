"""Bind literal body/call control and actual non-adoption/non-tree frames.

The ordinary current BEFORE ownership/constructor/history domain still needs
whole-scope review before D3 promotion; no desired unchanged result is assumed.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_outer_binding as preceding

MODULES = ['SourceDfsEntryObservations', 'SourceDfsLiteralBody', 'SourceDfsLiteralCall', 'SourceDfsLiteralDeletionFrame']


def products():
    previous = (FORMAL / 'DFS_OUTER_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete outer startup binding differs')
    module = ast.parse((REPO / 'dfs.py').read_bytes())
    insertion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_inc_add_edge_dfs')
    deletion = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'do_dec_remove_edge_dfs')
    hybrid = insertion.body[2]
    loop = hybrid.body[1]
    require([n.name for n in deletion.body[1:4]] == ['delHybridDFSRecursive', 'delHybridDFS', 'locateNextTrigger'], 'Deletion definition prefix differs')
    require(isinstance(deletion.body[4], ast.If) and isinstance(deletion.body[4].body[0], ast.Return), 'Actual deletion guard/return differs')
    anchors = [('insertion_guard', insertion.body[3]), ('literal_stack', hybrid.body[0]),
               ('literal_while', loop.test), ('literal_f_header', loop.body[0]), ('literal_u_header', loop.body[1]),
               ('pending_branch', loop.body[2]), ('graph_root_snapshot_rhs', loop.body[2].body[-1].body[-1]),
               ('finish_pop_continue', loop.body[3]), ('old_index_select', loop.body[4]),
               ('same_frame_increment', loop.body[5]), ('both_candidate_modes', loop.body[6]),
               ('deletion_fresh_visited', deletion.body[0]), ('deletion_return_guard', deletion.body[4])]
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'checked_complete_outer_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'complete_insertion_ast_sha256': digest(insertion), 'complete_deletion_ast_sha256': digest(deletion),
        'source_anchors': {name: {'lines': [node.lineno, node.end_lineno], 'ast_sha256': digest(node)} for name, node in anchors},
        'lean_module_sha256': {name: hashlib.sha256((FORMAL / 'LNF' / 'Reducible' / (name + '.lean')).read_bytes()).hexdigest() for name in MODULES},
        'pure_observations': 'sourcePendingEntry_pureObservations CONSTRUCTS while=true, same header environment and children initialized=false-test on the produced heap using actual visited/time/mode/clear/fresh-copy/children writes. Header identity comes from actual retained f/u values and unchanged stack top, not an after-header certificate. The graphSafe before condition is DERIVED from actual preceding phase Reach and its prefix/protected alternative.',
        'literal_body': 'SourceLiteralTailRun has exactly finish/pop/continue, skip, Tree-push and graph-reparent/max/push effects, and NO extra while/header/pending observations. SourceLiteralBodyStep includes original header/pending direction and sequences pending entry then literal tail in one iteration. sourceLiteralBodyRun_phases inducts actual literal bodies; extra phase observations are DERIVED after writes. Computed Tree indices come from same raw remove/add/clear arguments, not chosen correct future Trees.',
        'root_exhaustiveness': 'SourceLiteralRootPrefix retains actual graph entry, live mutable clear and false root comparison and overapproximates every possible remaining root-comprehension continuation/output. sourceLiteralRootPrefix_impossible derives node!=root from before parent/root invariant and actual helper result, frames actual root attribute through clear and contradicts the actual comparison. This branch is included in literal body coverage and excluded by proof BEFORE any unmodeled comprehension result. No broader reverse/root enumeration, physical count or cost is asserted.',
        'literal_call': 'SourceLiteralHybridCallRun includes literal stack initializer, arbitrary finite literal body Reach and actual final while=false. Current final memory/empty stack and actual Tree.pred[y] field/dictionary-chain read are outputs. Actual outer startup and OLD Jungle derive active final Tree.pred[y]=x and old parent!=x. SourceInsertionLiteralRun retains both original top-level guard branches with actual fresh visited/definitions/startup/call. Non-adoption is the actual final Tree.pred[y]!=x observation; it is NOT unchanged Jungle/heap/parents supplied as a premise.',
        'all_fields': 'sourceInsertionLiteral_nonAdopting_frame derives that non-adopting completed literal execution takes the early-return branch, since actual active execution adopts. Fresh allocation frames EVERY pre-existing heap object without role/separation inputs. ExistingObjectFrame preserves complete object contents and ordered dictionaries/arrays, all attributes, key absence/domain and aliasing. allFields specializes every one of seven Tree attributes and every old container read, including all interval cells and reverse mapping; the new private visited object is not an existing backend object.',
        'deletion': 'SourceDeletionLiteralRun retains actual fresh visited and three inert definitions, actual != guard and an ARBITRARY mutating-suffix relation. Current old parent/label reads derive guard true for non-tree input, so every continuation is excluded. Fresh-allocation object frames preserve every old field/key/list/alias as in insertion. No desirable suffix or after-state certificate is assumed.',
        'normal_domain': 'Ordinary native integer labels, typed current graph/Tree/clock views and normal source operation semantics. Before SourceOuterMemory contains logical ownership/current field invariants, not a desired after configuration. Normal optional Tree level-write/read-only-validation footprints are retained. No total exception/termination, physical callback/read-count/event/ABI/allocator/GC/GIL/compiler or cost equality is newly proved.',
        'residual_scope': 'NEXT whole D3 domain/statement review and smallest necessary current BEFORE ownership/constructor/restore-history bridge: connect SourceOuterMemory to actual maintained constructor/update/caller objects without an ownership or current-history certificate, or document and prove the exact already-authorized ordinary representation interface for the entire paper scope. Do not silently narrow to a chosen normal trace. The literal body/top-level classification and every-field frames are now derived within the explicit normal current-representation domain; whole D3 status remains partial until this remaining domain/scope is discharged and reviewed. Then concrete snapshot/restore binding, D1/D2 and repair/caller. Preserve broader reverse/root, full configuration, total exception/termination and physical/cost gaps; all prior proofs/counterexamples/corrections/retractions/original checkers/resource guards unchanged. Both papers incomplete; Goal active, reducible first; statuses may advance on complete reviewed scopes.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = FORMAL / 'DFS_BODY_SOURCE_BINDING.json'
    data = products()
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'D3 literal body/call/non-adoption field scope differs')
    print('Frozen insertion/deletion/Tree ASTs, literal body/control and every-old-field source binding passed')


if __name__ == '__main__':
    main()
