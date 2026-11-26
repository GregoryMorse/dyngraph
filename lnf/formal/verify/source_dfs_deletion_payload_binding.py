"""Bind complete finite deletion probe payload preservation and exact residual domain."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, require
import source_dfs_probe_payload_binding as preceding

MODULES = ['SourceDfsSnapshotDeletionTree', 'SourceDfsDeletionCursorMemory',
           'SourceDfsSnapshotDeletionPrimitives', 'SourceDfsSnapshotDeletionEntry',
           'SourceDfsSnapshotDeletionStack', 'SourceDfsSnapshotDeletionLoop',
           'SourceDfsSnapshotDeletionWhole', 'SourceDfsSnapshotDeletionRestore']


def products():
    previous = (FORMAL / 'DFS_PROBE_PAYLOAD_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete insertion/node probe source/domain binding differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 55, 'Complete deletion payload declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_insertion_probe_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'Tree_and_selector': 'Actual Tree remove/add and ordered first/after virtual/real branches derive saved payload frames. CURRENT root/child/parent owners come from current fields and all-key child registry. Ordinary before Tree.succ reference binds the exact registry; prior actual attribute frames transport it, and actual snapshot capture supplies this ordinary read. Original locateNextTrigger source order, fresh unused cache, readonly selection/reverse/current parent/LCA reads and remove/ordered add frame saved payloads WITHOUT claiming selector correctness or D2; preserved counterexamples/unapplied corrections unchanged.',
        'cursor_memory': 'DeletionCursorMemory tracks ONLY actual active stack-frame addresses, typed attribute objects and stored iter references owned private21. Actual six-field frame allocation iter=None, fresh native/reverse cursor21 allocation and literal iter store construct this metadata. Noniter writes preserve iterator fields; native primitive histories preserve attribute objects and owner labels. This does NOT infer saved array payload preservation from generic array history. Every frame/cursor/stack receiver in whole deletion comes from prior actual source operations, not supplied per-point future iterator/owner certificates.',
        'complete_deletion': 'Actual visited3/work23/vc24/window4/stack22/frame0/cursor21 source allocations produce receiver ownership. Timestamp/reverse/ci/visited/vc writes, LIVE clear, iterator creation/native/reverse next, both entry modes, pending child clear-before-trigger and both selector handoffs, every graph/tree candidate push/skip, StopIteration/time/post/pop/empty return or parent trigger/r/pending handoff produce payload frames AND next cursor metadata. Complete finite body/while/hybrid/subTree/top-level early-return and active alternatives derive SnapshotPayloadFrame and all-six DfsSnapshotContents/SnapshotSavedMemory OUTPUTS. No desired unchanged-after/final forest/accepted selector-oracle/compiled probe history/idempotence or per-point future frame/owner input.',
        'capture_deletion_restore': 'Actual all-six capture supplies Tree.succ before-pointer/after attribute transport, saved contents and metadata/current storage. Actual COMPLETE finite normal deletion supplies its OWN saved payload frame; actual six-field restore derives original final data/absent keys/key/list order and entire original Tree object. No after-interface/private-frame/correct snapshot certificate. Helper composition does not prove pure resulting-jungle/caller graph rollback/rejection control/total physical Python execution.',
        'domain': 'Existing AST-bound finite successful normal logical native integer-key/container/default Tree flag/Boolean snapshot domain. Before input key Nodup/completeness and current source-created storage are ordinary input shape/data. Logical private/cursor/stack/string-map erasure does not claim native iterator layout/invalidation/exception/interpreter equivalence, termination, sort/cost or allocator/ABI/GC/GIL/compiler refinement. Current caller operands/graph edits/normal-domain acceptance still require full source binding and review.',
        'complete_finite_normal_deletion_saved_payloads_proved_in_current_domain': True,
        'deletion_frame_cursor_memory_derived_from_actual_source_allocations_and_stores': True,
        'deletion_all_private_receivers_derived_not_future_certificates': True,
        'actual_capture_deletion_restore_original_data_proved_in_current_domain': True,
        'complete_insertion_and_deletion_helper_saved_payload_frames_in_current_domains': True,
        'ordinary_before_succ_pointer_derived_from_actual_capture': True,
        'native_iterator_invalidation_exception_interpreter_correspondence_complete': False,
        'caller_graph_update_and_cleanup_payload_binding_complete': False,
        'every_caller_rejection_and_graph_new_node_rollback_complete': False,
        'full_snapshot_content_and_rejection_correspondence_complete': False,
        'complete_bytewise_heap_and_alias_restoration_claimed': False,
        'original_selector_D2_correctness_claimed': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'DFS_DELETION_PAYLOAD_REVIEW.md reviews ENTIRE snapshot/D3 scope. Complete finite normal deletion saved payload/capture-deletion-restore clause closed; prior insertion/default-node clauses preserved. Current receiver/cursor metadata derived source allocation/operations. Whole caller graph/rejection/native domain and UF fallback rebuilt pre-jungle equality still open; both statuses partial.',
        'next_scope': 'Bind caller graph creation/membership/withdrawal/reinsertion/new-node cleanup and exact receiver/operand snapshots, every harness/dom/UF insertion/deletion rejection/offline-check/rethrow/LNF precommit/native domain route. Source/kernel review UF fallback rebuilt pre-jungle equality, no consistent-rebuild-equals-old/idempotence premise. Preserve detached old-array current values/fresh cell identities and all prior proofs/axioms/inputs/editions/counterexamples/corrections/retractions/checkers/caps/D1-D2/configuration/repair/caller/physical/cost/sort/exception/termination gaps. Whole statuses advance only entire proof/review; Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_DELETION_PAYLOAD_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Complete deletion saved payload/cursor/domain binding differs')
    print('Whole retained source templates and33 prior bindings passed;55 complete deletion saved payload roots matched;caller graph/rejection/native scope still partial')


if __name__ == '__main__':
    main()
