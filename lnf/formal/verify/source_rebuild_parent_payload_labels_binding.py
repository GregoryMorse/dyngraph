"""Versioned binding for actual constructor and descent parent value labels."""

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
import source_caller_rebuild_decoded_children_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.parentDictionaryView_entries_unique', 'LNF.Reducible.DfsD3.sourceRebuildParentPayloadLabelDomain_decoded', 'LNF.Reducible.DfsD3.sourceTreeConstructor_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildParentPayloadLabelDomain_allocate', 'LNF.Reducible.DfsD3.sourceBackendSeed_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceTreeAddNode_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildTuplePush_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildDescend_parentPayloadLabelDomain']
def products():
    name = 'CALLER_REBUILD_DECODED_CHILDREN_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildParentPayloadLabels'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex rebuild dependency, arbitrary semantic label function. Constructor/seed require only their actual runs; descent uses BEFORE maintained storage and parent value-label domain, an actual BEFORE virtual_root field read, and a parent source label. No desired AFTER range, arbitrary-write history, SourceOuterMemory or assumed unchanged AFTER state. Real-parent labels across every native scan/while iteration must still be derived from semantic pending rows.',
        'closed_clause': 'Actual Tree constructor and Tree/clock seed establish a parent dictionary value-label domain. Integer parent reads in that domain decode to semantic labels; Python None remains allowed for the virtual row. Actual default add_node retains old parent entries and assigns the executed virtual-root label. Actual add_edge assigns its semantic source label, including the virtual branch. Actual tuple pushes preserve the dictionary. Their composition proves sourceRebuildDescend_parentPayloadLabelDomain without AFTER range premises.',
        'residual': 'Next sourceRebuildPrepare_parentPayloadLabelDomain: frame the actual parent view through visited insertion, interval/reverse clock writes and iterator allocation; use owner separation and actual heap types. Then sourceRebuildScan_parentPayloadLabelDomain and sourceRebuildWhile_parentPayloadLabelDomain compose descent with semantic active-node labels, seed/return and actual caller binding; derive sourceRedSeqRegistration_wholeRebuildDecodedParentMemory. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PARENT_PAYLOAD_LABELS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild parent payload labels binding changed')
    print('Rebuild parent payload labels source binding passed; whole scopes partial.')
if __name__=='__main__':main()
