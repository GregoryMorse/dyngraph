"""Versioned binding for actual descent native child and exact parent rows."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_rebuild_completed_posts_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceTreeAddNode_parentDictionaryView', 'sourceTreeAddEdge_childDictionaryFrame',
    'sourceTreeAddEdge_parentRow', 'sourceRebuildDescend_childParentRows']]
def products():
    name = 'REBUILD_COMPLETED_POSTS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildChildParentRows', 'SourceDfsRegisteredRowKeys', 'SourceRebuildTupleContinuation', 'SourceDfsTreeCore'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite descent under BEFORE maintained backend storage and literal default Tree.add_node/add_edge and two tuple-push runs. The executed node parent assignment derives a typed ParentDictionaryView; actual edge guards and existing treeAddCore_parent handle virtual-root early return and real-parent write. Actual child row lookup is derived from sourceTreeAddNode_rowKey and protected child dictionary; final maintained ChildCellRegistry derives owned array typing. No AFTER row-read, parent-view, child payload, SourceOuterMemory, semantic Jungle certificate, stack-owner or unchanged-state premise. Full caller scope remains the inherited fixed-vertex edge-update domain; this batch supplies a descent dependency, not whole visited/caller row coverage.',
        'closed_clause': 'The executed default node assignment derives a typed parent dictionary view after the actual root-child append. Actual default edge execution preserves the entire child dictionary and derives target parent equal to the exact source integer through the previously proved treeAddCore_parent, including virtual early return. Actual descent composes passed sourceTreeAddNode_rowKey, edge child dictionary frame, exact parent binding and existing sourceRebuildTuplePush_dictionaryFrame through both pushes. Maintained storage after those exact statements yields the child-list owner and native array. Final output derives child lookup, child owner/array, parent attribute/dictionary type and exact child-parent integer lookup without desired AFTER premises.',
        'residual': 'Next sourceRebuildDescend_existingRowDomains: preserve old child row keys using sourceTreeAddNode_oldRowKey and edge/tuple dictionary frames; preserve integer parent entries for other keys through actual node/edge writes, while the new child uses sourceRebuildDescend_childParentRows. Compose pending provenance, preparation/scan/while and actual seed root to derive visited and caller native row domains. Native child/parent semantic domains, timestamp order/reverse exactness, Jungle/parent/clock correspondence, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_CHILD_PARENT_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild child parent rows binding changed')
    print('Rebuild child parent rows source binding passed; whole scopes partial.')
if __name__=='__main__':main()
