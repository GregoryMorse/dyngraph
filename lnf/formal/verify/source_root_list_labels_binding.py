"""Bind actual root-list construction Tree updates capture restore and iterator label domain."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_deletion_lca_labels_binding as preceding
MODULES=['SourceRootListNodeMemory', 'SourceRootListTreeRemoval', 'SourceRootListTreeAddition', 'SourceRootListOrderedAddition', 'SourceRootListRestoreIteration']

def products():
    previous=(FORMAL/'DELETION_LCA_LABELS_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous LCA-control binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        source=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots+=['LNF.Reducible.DfsD3.'+name for name in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',source,re.M)]
    require(len(roots)==len(set(roots))==24,'Actual root-list label root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':79,'checked_previous_lca_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{name:hashlib.sha256((FORMAL/'LNF/Reducible'/(name+'.lean')).read_bytes()).hexdigest() for name in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'Current native iterator decoding needs source-generated root_succ node labels. Derive separate constructor allocation, actual Tree changes, saved root capture/full restore and current iterator/next join. No runtime layer.',
        'construction':'Literal Tree constructor produces root_succ pointer, rootChildren owner and empty array. root_succ remains separate from succ[virtual_root], without pointer/payload identity assumption.',
        'updates':'Actual virtual remove erases real-node values; virtual add appends decoded real target; BOTH ordered methods use actual index/take/insert/drop. Actual real child-row writes are separated by source-derived indexed roles; dictionary writes protect arrays. Method attribute frames preserve root_succ reference. Real target input is ordinary BEFORE data; ordered hierarchy guard derives it.',
        'snapshot_restore':'Current root-list and actual snapshot reads derive real saved-root data; literal capture yields encoded saved list. Full six-field restore uses ordinary BEFORE saved contents/roles/native key completeness/uniqueness/depth mode and real root data to derive current root-list field/owner/contents; actual subtree preserves old root payload/role. No desired AFTER certificate or exact old-row identity.',
        'iterator':'Current derived RootListNodeMemory supplies root field/array data to actual receiver selection, cursor allocation and actual next-yield semantic N. BEFORE child/graph/root and reverse all-key domain remain explicit; full interleaved cursor/domain transport remains.',
        'desired_after_owner_field_root_frame_decoder_hierarchy_state_oracle_certificate_assumed':False,
        'knownNext_or_future_label_certificate_assumed':False,
        'root_succ_equals_succ_root_or_native_order_identity_assumed':False,
        'selector_correctness_Jungle_root_region_or_termination_claimed':False,
        'SourceOuterReads_previously_discharged':['childField', 'parentField', 'parentTyped', 'levelTyped', 'reverseTyped', 'rootRead'],
        'SourceOuterReads_new_partial_contributions':['bindings: source-generated root_succ real labels through constructor/edge/ordered/capture/restore/subtree and iterator/next', 'bindings: actual distinct root_succ pointer/role/data from source effects, not desired AFTER memory; virtual_root rootRead is separate'],
        'SourceOuterReads_residual':['node-add/remove initialization/update-history and interleaved root-list/receiver/cursor transport', 'current reverse all-key event labels', 'remaining entry/candidate/finish/body/while optional control and complete semantic child/parent/clock/Jungle correspondence', 'legal constructor/update/restore graph/hierarchy/source specialization and accepted caller normal/error/existence/termination/driver domains', 'nilOnlyRoot complete legal histories and concrete caller binding'],
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,
        'whole_snapshot_binding_closed':False,
        'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'ROOT_LIST_LABELS_REVIEW.md reviews whole D3/snapshot and all17 fields before further dependency. All187 scopes retained; promote only whole scope proved/reviewed. Both papers incomplete; Goal active/reducible first.',
        'next_scope':'Complete root-list node-update and interleaved receiver/cursor transport, derive actual reverse event/all-key label coverage and remaining controls, then full semantic child/parent/clock/Jungle/legal caller composition. Reuse root constructor/Tree/capture/restore/iterator, LCA/pending, vc/predecessor/ordered/frame proofs. Whole D3 review before layers; snapshot next, D1/D2/configuration/repair/caller after.',
        'preserved_residual':'Original selector/shortcut/repair/raw-bound refutations/corrections/retractions/proofs/checks/caps, wider initialization/nonvirtual/fresh/incoming/env/enumeration/implicit-error/existence/termination/driver domains, old-row/detached-alias/bitwise/native-order/UF/physical/cost/cache/math/evidence/irreducible scopes, supplementary prior successes/failures.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'ROOT_LIST_LABELS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'Actual root-list label binding differs')
    print('Immutable7f21 whole source templates and79 prior bindings passed;24 root-list-label roots matched;whole scopes andlegal-history domains partial')
if __name__=='__main__':main()
