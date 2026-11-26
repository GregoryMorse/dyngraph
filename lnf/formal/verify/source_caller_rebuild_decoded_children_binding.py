"""Versioned binding for actual whole rebuild fresh real-vertex child decoding."""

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
import source_rebuild_child_fresh_history_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildSetup_occupancyExtension', 'LNF.Reducible.DfsD3.sourceTreeOptionalLevel_occupancyExtension', 'LNF.Reducible.DfsD3.sourceTreeConstructor_occupancyExtension', 'LNF.Reducible.DfsD3.sourceBackendSeed_occupancyExtension', 'LNF.Reducible.DfsD3.sourceBackendSeed_childCellFreshDomain', 'LNF.Reducible.DfsD3.sourceWholeRebuild_reachableChildCellsFresh', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_wholeRebuildScopedPayloads', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_wholeRebuildDecodedChildMemory']
def products():
    name = 'REBUILD_CHILD_FRESH_HISTORY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceWholeRebuildChildFreshness','SourceCallerRebuildDecodedChildren'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex edge-update caller scope, arbitrary live origin; actual initialization, finite registration and chronological seed operations; label Option V injective, virtual0/root1 and all V registered or root; actual sources array allocation and finite unordered native whole rebuild. Setup/seed freshness takes only BEFORE occupancy extension; whole rebuild derives it from reflexivity. Decoded payloads/layout come from executed source operations with no desired AFTER premises or SourceOuterMemory. No equality with the paper Jungle is asserted.',
        'closed_clause': 'Actual setup and Tree constructor (including optional depth allocation) preserve input occupancy. Actual Tree/clock seed derives reachable child-cell freshness. Whole finite native rebuild composes seed, maintained loop history and return allocation to derive freshness of every reached child cell relative to its input heap. Actual root1 registration, chronological paired seed edges and native root enumeration establish scoped real-vertex payloads. Their fresh reached cells decode to List V, yielding a source-derived ChildLayout V and ChildMemory with encoded real-vertex lists.',
        'residual': 'Next sourceRedSeqRegistration_wholeRebuildDecodedParentMemory: derive a semantic real-or-virtual parent layout/content from actual registered labels, native integer parent rows and executed parent writes, without AFTER label-range premises. Then bind current child/parent/clock memory to the exact paper Jungle and clock semantics. Timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REBUILD_DECODED_CHILDREN_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller rebuild decoded children binding changed')
    print('Caller rebuild decoded children source binding passed; whole scopes partial.')
if __name__=='__main__':main()
