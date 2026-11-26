"""Versioned binding for actual caller constructed clock memory."""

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
import source_whole_rebuild_reverse_labels_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedReverseNodeReads', 'LNF.Reducible.DfsD3.sourceReverseNodeReadDomain_decodedReads', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedClockMemory']
def products():
    name = 'WHOLE_REBUILD_REVERSE_LABELS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerConstructedReverseReads', 'SourceCallerConstructedClockMemory'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual caller init, registration of covered injective vertex labels with root1/virtual0, chronological paired seed edges, sourced rebuild argument and finite native whole rebuild. BEFORE origin live storage only as specified by existing caller lemmas; derived graph input reads, registry and real combined enumeration discharge rebuild premises.',
        'closed_clause': 'Actual fixed-vertex caller registration and chronological seed/rebuild derive all present reverse values as semantic Option V labels. Optional decoding includes absent reads. Composed the six-part Nat interval-row results and actual reverse dictionary typing into a constructed ClockEventMemory certificate, with owned interval cells. Three roots; no desired AFTER or SourceOuterMemory premises. The certificate does not constrain time/window fields or prove timestamp correspondence.',
        'residual': 'Next sourceRedSeqRegistration_constructedGraphSourceMemory: combine actual caller wholeRebuildGraphReads with derived live graph-cell registry/ownership, then compose constructedOuterMemory from passed GraphHierarchy/ClockEventMemory and actual environment/root bindings. Timestamp correspondence/order, time/window semantics, semantic Jungle, reverse incidence, acyclicity, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTED_CLOCK_MEMORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller constructed clock memory binding changed')
    print('Caller constructed clock memory source binding passed; whole scopes partial.')
if __name__=='__main__':main()
