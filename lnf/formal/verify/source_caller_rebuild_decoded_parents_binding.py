"""Versioned binding for actual whole rebuild and caller decoded parent rows."""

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
import source_rebuild_loop_parent_labels_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceWholeRebuild_parentPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_wholeRebuildParentPayloadLabels', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_wholeRebuildDecodedParentMemory']
def products():
    name = 'REBUILD_LOOP_PARENT_LABELS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceWholeRebuildParentLabels','SourceCallerRebuildDecodedParents'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex edge-update caller scope, native rebuild order=None. BEFORE live storage, injective Option V integer labels with virtual zero/root one, all real vertices covered by actual registration/root, executed initialization/registration/chronological seed edges/source argument and whole rebuild. Generic whole lemma uses actual graph reads, typed input root list/dictionary and real root enumeration. Parent reads are integer label encodings; virtual parent integer zero is distinct from Python None. No Jungle equality or AFTER layout supplied.',
        'closed_clause': 'Actual whole native rebuild initializes parent payload labels from the executed Tree/clock seed, derives virtual_root/succ reads from constructor attributes, and composes the executed while and return allocation. Actual registration and chronological caller seeds provide the graph/root-list domain. Every real vertex parent row decodes to a real-or-virtual semantic vertex with actual parent dictionary address, owner and type. Three roots; no desired AFTER range or SourceOuterMemory premise.',
        'residual': 'Next sourceRedSeqRegistration_wholeRebuildDecodedRowLayout: compose passed decoded child/parent memory, completed interval row addresses and sourced chronological graph reads into one actual fixed-vertex address layout. Use existing existential witnesses/Classical.choose; derive every owner/type/read from execution. Then prove virtual-root Python-None row and child/parent consistency before GraphHierarchy; semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REBUILD_DECODED_PARENTS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller rebuild decoded parents binding changed')
    print('Caller rebuild decoded parents source binding passed; whole scopes partial.')
if __name__=='__main__':main()
