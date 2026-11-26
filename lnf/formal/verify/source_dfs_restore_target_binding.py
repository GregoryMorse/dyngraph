"""Bind whole literal restore target data/alias composition and exact domain.

An immediate capture/restore helper composition is not a caller probe theorem.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, require
import source_dfs_snapshot_restore_binding as preceding

MODULES = ['SourceDfsRestoreTargetFrames', 'SourceDfsRestoreTargetData', 'SourceDfsRestoreTargetAliases']


def products():
    previous = (FORMAL / 'DFS_SNAPSHOT_RESTORE_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous saved-memory/whole restore/probe-owner binding differs')
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 18, 'Whole restore target declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_snapshot_restore_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'target_data': 'sourceDfsRestore_targetData derives DfsSnapshotReads on the final heap for ALL SIX literal restore fields. Child and interval mappings, every copied list value, absent keys and dictionary/list order; shallow parent/level/reverse dictionaries; root list contents; actual optional level condition; whole Tree attributes preserved. Current source contents/copy-cell roles, native key Nodup/completeness and matching current ordinary Boolean depth mode are BEFORE inputs. EVERY phase storage is produced by preceding source operations, source payloads protected by actual private frames, saved source/target separation derived from role provenance. Chronological disjoint region frames retain every earlier restored dictionary/list/level through all later writes. No desired after state/current-after interface/future frame/owner certificates.',
        'immediate_capture_restore': 'sourceDfsSnapshot_thenRestore_data composes actual all-six capture immediately followed by literal full restore. It derives saved memory, saved source contents and current storage itself and transports Boolean depth mode using actual attribute frames. Original input data/absence/order and full Tree object equalities result on final heap. This establishes helper composition WITHOUT an intervening probe; it does not prove a caller rejection/probe frame or probe/apply idempotence.',
        'identity_alias': 'sourceDfsRestore_targetPointers derives equality of EVERY Tree attribute read: succ/pred/root/level pointers, scalar flags, root and optional absence. Outer dictionaries remain at same literal receiver addresses; root slice preserves root-list receiver identity. sourceDfsRestore_nonRootArrayAliases derives CURRENT values of EVERY old array except the actual root slice receiver through all six restore operations, with no ownership premise for aliases. Source copied restore installs fresh child/interval arrays and leaves detached existing inner-array aliases at current probe values. It does not rewind external aliases, recursively copy nested Value references, equate freshly allocated identities, or prove complete bytewise heap restoration.',
        'normal_domain': 'Same existing logical/native integer-key/container model; successful finite normal helper runs, native key completeness/Nodup and actual Boolean depth match. Successful before storage is constructed by existing source seeds/history. Logical tuple/cursor/provenance erasure does not establish physical layout, exceptions, iterator invalidation or runtime/termination/cost refinement. No allocator/ABI/GC/GIL/compiler layer introduced.',
        'whole_six_final_target_data_composition_complete_in_current_domain': True,
        'immediate_literal_capture_restore_original_data_proved': True,
        'whole_restore_existing_nonroot_array_alias_current_values_proved': True,
        'whole_restore_all_Tree_attribute_pointer_reads_proved': True,
        'saved_payload_protection_through_actual_probes_complete': False,
        'every_caller_rejection_and_graph_new_node_rollback_complete': False,
        'original_before_correspondence_after_arbitrary_actual_probes_complete': False,
        'complete_bytewise_heap_and_alias_restoration_claimed': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'DFS_RESTORE_TARGET_REVIEW.md reviews ENTIRE snapshot/D3 scope before further layers. Finite chronological final-target composition and full restore identity/alias observations closed in explicit native input domain. Actual saved-payload protection through probes and complete caller routes remain open. Ownership equality alone does not prove payload preservation.',
        'next_scope': 'Derive saved PAYLOAD protection from ACTUAL insertion/deletion/add-node writes using reachable current private/cursor/stack owners from actual allocations; generic MaintainedBackendHistory array steps permit arbitrary writes and cannot supply this conclusion. Bind all harness/dom/UF rejection/graph-new-node cleanup/LNF precommit/native domain paths. UF fallback rebuild exact pre-jungle equality must be source/kernel reviewed, never assumed. Preserve prior proofs/axioms/inputs/editions/counterexamples/corrections/retractions/checkers/caps and honest D1/D2/repair/caller/physical/cost/sort/exception/termination gaps. Whole statuses advance only entire proof/review; Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_RESTORE_TARGET_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole restore target data/alias/domain binding differs')
    print('Whole retained source templates and31 prior bindings passed;18 complete restore target roots matched;probe/rejection scope still partial')


if __name__ == '__main__':
    main()
