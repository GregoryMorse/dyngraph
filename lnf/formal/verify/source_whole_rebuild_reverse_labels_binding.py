"""Versioned binding for actual whole rebuild reverse reads."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_existing_rows_binding
import source_caller_constructed_nat_clock_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildDescend_reverseDictionaryFrame', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_reverseNodeLabels', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_reverseNodeLabels', 'LNF.Reducible.DfsD3.sourceRebuildScan_reverseNodeLabels', 'LNF.Reducible.DfsD3.sourceReverseNodeReadDomain_labels', 'LNF.Reducible.DfsD3.sourceRebuildWhile_reverseNodeLabels', 'LNF.Reducible.DfsD3.sourceWholeRebuild_reverseNodeLabels']
def products():
    name = 'CALLER_CONSTRUCTED_NAT_CLOCK_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildReverseDictionaryFrame', 'SourceRebuildReverseNodeLabels', 'SourceRebuildReverseLabelLoop', 'SourceWholeRebuildReverseLabels'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite native rebuild; BEFORE live storage, graph-cell registry, semantic graph input reads, virtual label zero, typed source/graph dictionary and real-label combined enumeration. Whole rebuild derives reverse typing and initial empty label domain from its constructor. Pending-row provenance derives every active node; no assumed AFTER reverse value or whole-run oracle.',
        'closed_clause': 'Actual tree descent preserves the reverse dictionary. Entry/prepare/scan encode only semantic nodes; actual pending-row while induction and empty reverse seed derive the whole-rebuild reverse-read domain. Every present value equals an integer label of an Option V vertex, not merely already-integer values. Derived compatibility with audited ReverseNodeLabels. Seven roots; no desired AFTER or SourceOuterMemory premises.',
        'residual': 'Next sourceRedSeqRegistration_constructedReverseNodeReads: reuse sourcedGraphInputReads and seedRealKeys/real enumeration from constructedRowDomain, then apply sourceWholeRebuild_reverseNodeLabels. Compose the caller Nat rows with reverse dictionary typing and choose decoded optional reads, including absence, for ClockEventMemory. Timestamp correspondence/order, time/window semantics, semantic Jungle, reverse incidence, acyclicity, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'WHOLE_REBUILD_REVERSE_LABELS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Whole rebuild reverse reads binding changed')
    print('Whole rebuild reverse reads source binding passed; whole scopes partial.')
if __name__=='__main__':main()
