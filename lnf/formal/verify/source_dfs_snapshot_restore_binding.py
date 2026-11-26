"""Bind actual saved-memory/restore/probe-owner proof and exact residual scope.

Probe owner transport does not assert unchanged saved payloads or whole rejection.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, require
import source_dfs_snapshot_binding as preceding

MODULES = ['SourceDfsRestorePrivateFrame', 'SourceDfsSnapshotSavedMemory',
           'SourceDfsSnapshotProtectedContents', 'SourceDfsRestoreRegions', 'SourceDfsSnapshotProbeOwners']


def products():
    previous = (FORMAL / 'DFS_SNAPSHOT_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous all-three literal snapshot/restore/caller domain binding differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 46, 'Saved-memory/restore/probe-owner declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_snapshot_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'whole_restore_private_frame': 'Actual complete six-field restore derives PrivateStorageFrame for EVERY previously owned private object and owner. Targets derive current owners from constructed child/clock registry and actual parent/root/level/reverse reads; current storage at each later phase is produced by preceding actual operations. Fresh entire comprehensions frame every prior object and derive owner transport through produced history. No per-point future owner/storage/private-frame or desired after-certificate.',
        'actual_capture_saved_memory': 'SnapshotSavedMemory roles and child/interval copied-cell registries are outputs of actual all-six SourceDfsSnapshotRun and its source allocations/metadata. Copy dictionaries private7; parent/level/reverse shallow copies30; roots31; child/interval copies33/34. Ghost logical provenance, not new runtime tags/layout/compiler layer. Later actual allocations/copy operations frame earlier produced saved objects and preserve owner labels.',
        'saved_payload_restore_protection': 'SnapshotDictionaryLists/SnapshotLevelContents/DfsSnapshotContents transport through a proved private frame using the actual captured cell registry/owners. sourceDfsRestore_snapshotContents supplies the COMPLETE restore-generated frame itself and proves all-six saved payloads survive restore with their metadata. This refers to saved source payloads, not yet final mutable target payloads or original-before data after arbitrary probes.',
        'source_target_separation': 'Saved children/interval source references cannot equal mutable targets because actual capture private7 differs from constructed target childDictionary/intervalDictionary. General snapshotReceiver_separate handles parent/level/reverse/root current reads; supplied separation is replaced by source-derived owner facts. Capture/current metadata is an output of source, not a new wanted-after ownership packet.',
        'chronological_region_frames': 'Actual clear/update/shallow/slice/optional-level/interval-copy operations derive StoredRegionFrame for regions disjoint from the CURRENT actual receiver role. Comprehension frames all prior objects/owner labels. Array-cell dictionary data transports using current constructed child/interval registries. These are finite necessary building blocks for all-six final-target composition; composition itself remains open.',
        'actual_probe_owner_binding': 'sourceMaintainedHistory_privateOwners handles actual primitives/private-frame writes/full restore using current source-produced storage. sourceInsertionProbe_snapshotReferenceOwners specializes COMPLETE existing literal insertion with ordinary before Jungle/payload/native source memory and source-generated history. sourceDeletionProbe_snapshotReferenceOwners specializes COMPLETE finite normal logical deletion using its generated history. Both prove saved REFERENCE owner labels, with no idempotence or compiled probe history supplied. Owner equality alone does not prove saved heap/payload equality.',
        'complete_literal_restore_saved_private_frame_proved': True,
        'saved_capture_roles_and_cell_registry_derived_from_actual_run': True,
        'all_six_saved_payloads_preserved_by_actual_complete_restore': True,
        'actual_insertion_deletion_saved_reference_owner_transport_proved': True,
        'saved_payload_protection_through_actual_probes_complete': False,
        'whole_six_final_target_data_composition_complete': False,
        'full_snapshot_content_and_rejection_correspondence_complete': False,
        'whole_snapshot_binding_closed': False,
        'whole_D3_closed': False,
        'review': 'DFS_SNAPSHOT_RESTORE_REVIEW.md reviews whole snapshot/D3 scope before further layers. Named finite saved-memory/separation/whole-restore-private protection/chronological region/probe-owner gap closed in current native domain. Full final target six-field payload/order/identity/alias composition and actual probe saved-payload protection still missing. No supplied desired after state or inferred unchanged snapshot from owner labels.',
        'next_scope': 'Compose actual all-six final target data from source-derived receiver separation and chronological region frames, then derive saved payload protection from actual insertion/deletion/add-node writes. Finish every harness/dom/UF rejection/graph-new-node rollback/LNF precommit/native domain path. UF fallback rebuild exact pre-jungle correspondence remains unproved; inspect source/kernel instead of assuming idempotence. Preserve all prior proofs/axioms/counterexamples/corrections/retractions/editions/sources/checkers/caps and physical/interpreter/cost/sort/exception/termination/D1-D2 gaps. Whole statuses advance only entire proof/review; both papers incomplete; Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_SNAPSHOT_RESTORE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Saved-memory/whole restore/probe-owner/domain binding differs')
    print('Whole retained source templates and30 prior bindings passed;46 saved-memory/restore/probe-owner roots matched;final target/probe payload/rejection scope still partial')


if __name__ == '__main__':
    main()
