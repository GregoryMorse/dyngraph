"""Versioned binding for actual descent preservation of existing native row domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_child_parent_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceTreeAddNode_oldParentRow', 'sourceTreeAddEdge_oldParentRow',
    'sourceRebuildTuplePush_treeRowDomain', 'sourceRebuildDescend_existingRowDomains',
    'sourceRebuildTreeRowDomain_ownedReads']]
def products():
    name = 'REBUILD_CHILD_PARENT_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildExistingRows', 'SourceDfsOldRowKeys'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'BEFORE maintained backend storage and an existing row domain (child key and typed parent dictionary view with integer entry); actual default node/edge and tuple-push/descent statements. Old-parent preservation requires the exact candidate different from the updated target; complete descent handles equal target using its previously derived new-child exact binding. BEFORE row domains are conserved here, not supplied as AFTER certificates. Actual seed/pending/visited/caller composition remains residual. Inherited fixed-vertex edge-update scope; no SourceOuterMemory, semantic Jungle certificate, desired AFTER reads, stack-owner or unchanged-state premise.',
        'closed_clause': 'Actual node allocation and child write protect the typed parent dictionary by object framing and role separation; the executed parent assignment preserves every other-key entry, followed by the actual root-child append. Actual default edge preserves other-key parent entries via existing treeAddCore_parent. Existing typed tuple-push dictionary result and actual attribute history protect complete child/integer-parent row domains. Actual descent preserves every existing domain: different child key uses sourceTreeAddNode_oldRowKey and node/edge/tuple parent frames; equal child key uses previously derived exact new-child rows. Maintained ChildCellRegistry turns the resulting key domain into owned child-array reads with integer parent lookup.',
        'residual': 'Next sourceRebuildPrepare_treeRowDomain: use actual visited-set insertion, nodeClock_intervalStore_treeFrame and nodeClock_reverseWrite_treeFrame, followed by iterator allocation or resume. Derive native next/exit/pop row frames; actual scan composes existing-domain preservation and new-child exact rows. Pending and visited induction with actual seed root must derive whole caller row domains, rather than assume BEFORE domains at the caller. Native semantic child/parent domains, timestamp order/reverse exactness, Jungle/parent/clock correspondence, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_EXISTING_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild existing rows binding changed')
    print('Rebuild existing rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
