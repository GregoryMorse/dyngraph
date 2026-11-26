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
import source_caller_constructed_clock_memory_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedGraphSourceMemory', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedOuterHeapReads']
def products():
    name = 'CALLER_CONSTRUCTED_CLOCK_MEMORY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerConstructedGraphMemory', 'SourceCallerConstructedOuterHeap'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual caller init, registration of covered injective vertex labels with root1/virtual0, chronological paired seed edges, sourced rebuild argument and finite native whole rebuild. Existing derived graph reads and maintained registry produce ownership. Exact labels and tree/child/interval/reverse/graph addresses agree in the common layout; unused window is unconstrained.',
        'closed_clause': 'Actual fixed-vertex caller registration and chronological seed/rebuild derive GraphSourceMemory ownership on the existing heap, without retagging. A shared SourceLoopLayout composes graph, GraphHierarchy and ClockEventMemory certificates with actual virtual-root read, nil-only-root parent property and paired-edge membership. Two roots; no desired AFTER or SourceOuterMemory premises. Heap certificates do not assert clock order/time/window or Jungle laws.',
        'residual': 'Next sourceRedSeqRegistration_constructedOuterMemory: bind the six literal callee environment names from the actual caller tuple/argument evaluation, reuse constructedOuterHeapReads to assemble SourceOuterMemory without desired reads. Then preserve/rederive this shared layout through fixed-vertex legal edge-update histories and review all17 read clauses. Timestamp correspondence/order, time/window semantics, semantic Jungle, reverse incidence, acyclicity, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTED_OUTER_HEAP_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller constructed outer heap binding changed')
    print('Caller constructed outer heap source binding passed; whole scopes partial.')
if __name__=='__main__':main()
