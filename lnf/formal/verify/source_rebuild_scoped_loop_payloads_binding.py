"""Versioned binding for actual finite native while scoped payload conservation."""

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
import source_rebuild_scoped_scan_payloads_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildWhile_scopedChildPayloadLabelDomain']
def products():
    name = 'REBUILD_SCOPED_SCAN_PAYLOADS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildScopedLoopPayloads'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex native traversal with BEFORE maintained storage, scoped payload domain, source graph reads, virtual label0, private8 root list containing real labels, private visited set, actual pending stack and semantic pending row provenance, and actual tree succ field. No desired AFTER reads/payload or SourceOuterMemory.',
        'closed_clause': 'Actual finite native while execution preserves scoped real-child payloads. Executed tuple pop derives active semantic node and cursor shape; fresh root/real preparation and resumed cursor frames derive actual prepared cursor ownership and receiver. Real/root scan conservation composes with scoped pop/prepare through finite while induction. No semantic frontier or per-descent child-realness premise is required.',
        'residual': 'Next sourceWholeRebuild_scopedChildPayloadLabelDomain: initialize scoped seed and semantic pending singleton from actual setup/constructor and source graph/root-list reads, preserve through actual return tuple. Derive reachable child-cell freshness relative to rebuild origin, then whole-caller encoded child rows. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SCOPED_LOOP_PAYLOADS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild scoped child payloads binding changed')
    print('Rebuild scoped loop payloads source binding passed; whole scopes partial.')
if __name__=='__main__':main()
