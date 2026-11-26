"""Versioned binding for real-node child payload preservation through actual descent."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_whole_rebuild_native_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRebuildChildPayloadLabelDomain_decoded', 'sourceRebuildChildPayloadLabelDomain_allocate', 'sourceRebuildChildPayloadLabelDomain_dictionaryWrite', 'sourceRebuildChildPayloadLabelDomain_append', 'sourceRebuildChildPayloadLabelDomain_remove', 'sourceTreeAddNode_childPayloadLabelDomain', 'sourceTreeAddEdge_childPayloadLabelDomain', 'sourceRebuildTuplePush_childPayloadLabelDomain', 'sourceRebuildDescend_childPayloadLabelDomain']]
def products():
    name = 'WHOLE_REBUILD_NATIVE_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildChildPayloadLabels', 'SourceRootListNodeMemory'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'BEFORE global owned child-list payloads contain labels of real nodes; actual allocation, dictionary writes, append/remove and default tree node/edge operations. Appended child differs from the designated semantic virtual root. Descent uses BEFORE maintained storage and owned private stack2, derives owner preservation through actual allocations, and executes both tuple pushes. No desired AFTER payload/frame, semantic Jungle certificate or SourceOuterMemory. Whole caller must still derive the BEFORE invariant and real yielded child.',
        'closed_clause': 'RealNodeValues for every owned child list survive allocation (new child cells empty), dictionary writes, real-label append and arbitrary first-equal removal. Actual default node creation and edge attachment compose these operations; private tuple pushes preserve child arrays using actual ownership separation. Actual rebuild descent composes node creation, edge attachment and both pushes. Standard existing decoding derives exact encodeNodes arrays and excludes the semantic virtual root. No equality to semantic Jungle child lists is asserted.',
        'residual': 'Next sourceRebuildPrepare_childPayloadLabelDomain and sourceRebuildScan_childPayloadLabelDomain: derive real yielded child from semantic graph reads/cursor or root-source provenance; carry global child payload invariant through actual clock, cursor, visited, pop, setup/seed and finite while. Then whole caller derives encoded child rows, and semantic parent/Jungle/clock chronology binds GraphHierarchy and event memory. R01 partial; timestamp order/reverse exactness, sorted traversal, remaining12, whole D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_CHILD_PAYLOAD_LABELS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild child payload labels binding changed')
    print('Rebuild child payload labels source binding passed; whole scopes partial.')
if __name__=='__main__':main()
