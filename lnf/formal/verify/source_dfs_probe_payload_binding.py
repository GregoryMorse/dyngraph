"""Bind actual full insertion/default-node probe saved payloads and residual scope."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, require
import source_dfs_restore_target_binding as preceding

MODULES = ['SourceDfsSnapshotProbeFrame', 'SourceDfsSnapshotProbeStatements',
           'SourceDfsSnapshotInsertionPending', 'SourceDfsSnapshotInsertionBody',
           'SourceDfsSnapshotInsertionRun', 'SourceDfsSnapshotInsertionRestore',
           'SourceDfsSnapshotNodePayload']


def products():
    previous = (FORMAL / 'DFS_RESTORE_TARGET_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete restore target source/domain binding differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 49, 'Actual probe payload declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_restore_target_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'saved_region': 'Actual snapshot capture roles private7/30/31/32/33/34 identify saved copy dictionaries, shallow dicts, roots, tuple, child/interval array cells. SnapshotPayloadFrame preserves every previously owned object and owner in this exact region. Registry/level/all-six contents transport includes every entry/list value, absence and order. No inference of heap equality from mere owner-label preservation; actual operation frames supply payload equality.',
        'actual_private_operations': 'Native append/pop/string dictionary write/selection/mode/children/visited insertion frames derive current receiver types from successful operations and current role ownership from reachable source memory. Generic helper role-exclusion inputs are discharged by actual current frame0/stack2/visited3/window4 or backend roles in the complete source theorem. Fresh allocations preserve all existing saved objects via liveness and actual heap freshness. No future owner/private-frame/interface certificates.',
        'complete_insertion': 'Actual pending entry visited/conditional timestamp/frame guard then Tree-copy/store or LIVE clear/graph-copy/store, all four initialized literal tails, exit/pop, selection, push, complete remove/add reparent and ci widening produce saved payload frames. Complete reachable prefix induction obtains CURRENT source memory from existing sourceHybridRun_projection and actual preceding run, uses source-generated history ONLY to derive current maintained storage, and composes its independently proved heap frames. Full outer visited/window/reparent/time/callee/startup and literal loop/call both early-return and active alternatives derive SnapshotPayloadFrame and DfsSnapshotContents/SnapshotSavedMemory OUTPUTS from ordinary BEFORE Jungle/current representations. No compiled probe history, wanted unchanged-after snapshot or probe/apply idempotence.',
        'capture_probe_restore': 'Actual all-six capture derives every owned-object frame, probe-entry SourceOuterMemory and saved metadata/contents from before input memory/data. Actual COMPLETE insertion probe supplies its own saved payload protection; actual complete restore derives original six-field final data/absence/key/list order and entire original Tree attribute object. Current Boolean depth mode transports through produced attribute frames. This helper composition has a current graph view at capture/probe entry; caller graph edge creation/withdrawal/rejection decisions/new-node cleanup remain separate unproved paths. It does not assert pure after-jungle correctness, caller rollback or total physical execution.',
        'default_node_creation': 'Actual default Tree.add_node allocates fresh child cell, writes children/parent from actual fields and appends CURRENT root list read from current child registry. add_node_dfs actual virtual-edge/root append, fresh interval store, two chained reverse writes, CURRENT augmented interval lookup/end+2 slot, final RHS/LHS root reads and reverse write all compose produced saved payload frames. Every receiver role derives constructed registry/preceding source operation; no desired final clock or new-node rollback certificate. Enabled depth/check callbacks and caller graph creation/cleanup remain separate.',
        'normal_domain': 'Existing source-bound finite successful normal native integer-key/container/Boolean mode/default node-flag representation domain. Private roles annotate existing logical source objects. String maps use Object.attributes as logical dictionary payload; tuple/cursor/stack erasures do not claim native layout/iterator invalidation, exceptions, interpreter/termination/cost/ABI/allocator/GC/GIL/compiler refinement. All old physical proofs/gaps preserved; no new physical layer.',
        'complete_literal_insertion_saved_payloads_proved_in_current_domain': True,
        'actual_capture_to_insertion_probe_entry_memory_derived': True,
        'actual_capture_insertion_restore_original_data_proved_in_current_domain': True,
        'complete_default_DFS_add_node_saved_payloads_proved_in_current_domain': True,
        'deletion_probe_saved_payloads_complete': False,
        'caller_graph_update_and_cleanup_payload_binding_complete': False,
        'every_caller_rejection_and_graph_new_node_rollback_complete': False,
        'full_snapshot_content_and_rejection_correspondence_complete': False,
        'complete_bytewise_heap_and_alias_restoration_claimed': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'DFS_PROBE_PAYLOAD_REVIEW.md reviews ENTIRE snapshot/D3 scope. Named complete insertion probe saved payload/capture-insertion-restore/default-node clause closed in current native domain. Complete deletion saved payload, caller graph editing/rejection cleanup/native acceptance and UF fallback rebuilt pre-jungle equality still open. Whole statuses partial.',
        'next_scope': 'Derive saved PAYLOAD preservation for actual finite normal deletion with current cursor/stack/vc/frame receivers traced from source allocations, then capture/deletion/restore original data. Compose caller graph creation/membership/withdrawal/reinsertion/new-node cleanup and all harness/dom/UF/LNF precommit/rejection routes. Review UF fallback rebuilt pre-jungle equality by source/kernel, no rebuild-equals-old premise. Detached inner aliases keep current probe values and fresh copies retain fresh identities. Preserve all prior proofs/axioms/inputs/editions/counterexamples/corrections/retractions/checkers/caps and D1/D2/configuration/repair/caller/physical/cost/sort/exception/termination gaps. Whole statuses advance only entire proof/review; Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_PROBE_PAYLOAD_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Complete insertion/default-node probe payload/domain binding differs')
    print('Whole retained source templates and32 prior bindings passed;49 actual insertion/default-node saved payload roots matched;deletion/rejection scope still partial')


if __name__ == '__main__':
    main()
