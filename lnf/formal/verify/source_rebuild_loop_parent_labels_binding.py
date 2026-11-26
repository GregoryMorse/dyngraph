"""Versioned binding for actual preparation scan and native while parent labels."""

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
import source_rebuild_parent_payload_labels_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildParentPayloadLabelDomain_treeFrame', 'LNF.Reducible.DfsD3.sourceRebuildParentPayloadLabelDomain_array', 'LNF.Reducible.DfsD3.sourceRebuildVisitedInsert_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildNext_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildScan_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildWhile_parentPayloadLabelDomain']
def products():
    name = 'REBUILD_PARENT_PAYLOAD_LABELS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildPreparedParentLabels','SourceRebuildLoopParentLabels'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex native rebuild dependency. Preparation/scans use BEFORE maintained storage and parent label domain; scans use an actual BEFORE virtual_root label read and active semantic parent. Native while additionally uses BEFORE graph input reads, actual root-list values/owners, visited/pending rows and semantic cursor provenance, and succ/root field reads. Every active label is obtained from the actual popped row. Whole setup/seed initialization and caller parent decoding remain to compose; no SourceOuterMemory or paper Jungle equality is assumed.',
        'closed_clause': 'Actual preparation preserves the parent value-label domain through visited insertion, interval/reverse writes and native/sorted iterator allocation. Actual next, exit-clock and finite scan steps preserve it; actual descent uses the active semantic parent label. Actual finite native while derives each active parent from executed popped semantic pending rows, obtains prepared cursor provenance and composes scan/recursive invariants. No AFTER parent-label range or per-child range oracle is supplied.',
        'residual': 'Next sourceWholeRebuild_parentPayloadLabelDomain: initialize the proved parent domain from actual Tree/clock seed, derive virtual_root/succ reads from constructor attributes, reuse actual setup/seed pending rows and root enumeration, compose native while and return allocation. Bind actual registration/chronological caller and decode integer native parent rows as real-or-virtual semantic nodes, yielding sourceRedSeqRegistration_wholeRebuildDecodedParentMemory. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_LOOP_PARENT_LABELS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild loop parent labels binding changed')
    print('Rebuild loop parent labels source binding passed; whole scopes partial.')
if __name__=='__main__':main()
