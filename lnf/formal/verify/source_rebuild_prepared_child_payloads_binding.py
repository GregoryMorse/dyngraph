"""Versioned binding for real-node child payload preservation through actual preparation and clock/private operations."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_child_payload_labels_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRebuildVisitedInsert_childPayloadLabelDomain', 'sourceRebuildIntervalStore_childPayloadLabelDomain', 'sourceRebuildEnterClock_childPayloadLabelDomain', 'sourceRebuildPrepare_childPayloadLabelDomain', 'sourceRebuildForeignArraySet_childPayloadLabelDomain', 'sourceRebuildNext_childPayloadLabelDomain', 'sourceRebuildExitClock_childPayloadLabelDomain', 'sourceRebuildPop_childPayloadLabelDomain']]
def products():
    name = 'REBUILD_CHILD_PAYLOAD_LABELS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildPreparedChildPayloads'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'BEFORE global owned child-list payload invariant; actual visited insertion, interval allocation/store, enter-clock, fresh/resumed native or sorted iterator preparation, foreign arraySet, next and exit-clock, and private stack pop. Next uses BEFORE native cursor owner11; exit uses maintained storage and actual interval lookup; pop uses stack owner2. No desired AFTER payload/frame or SourceOuterMemory. Global BEFORE invariant includes unrelated old cells and is only a support lemma domain, not an added whole-caller assumption.',
        'closed_clause': 'Actual visited set mutation frames arrays by object types. Interval allocation creates a foreign role, then executed dictionary writes preserve child arrays. Enter-clock and fresh/resumed preparation compose these operations and private cursor allocation. Actual native next index write is foreign by derived cursor owner; done/sorted branches are read-only. Exit derives interval-cell ownership from actual lookup before slot/reverse writes. Actual stack pop derives exact reverse-list decomposition and uses private owner2 to preserve all child arrays.',
        'residual': 'Next sourceRebuildScopedChildPayloadLabelDomain_seed: define payload domain restricted to cells allocated fresh relative to this rebuild origin, initialize from actual constructor seed, and derive reachable child-cell inclusion; carry address restriction through the proved primitive/descent/preparation operations without strengthening the existing live-origin caller domain. Then scan/while derives real yielded children from semantic graph cursors and root-source provenance. Whole-caller encoded child rows and semantic Jungle/parent/clock correspondence remain open, as do timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PREPARED_CHILD_PAYLOADS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild prepared child payloads binding changed')
    print('Rebuild prepared child payloads source binding passed; whole scopes partial.')
if __name__=='__main__':main()
