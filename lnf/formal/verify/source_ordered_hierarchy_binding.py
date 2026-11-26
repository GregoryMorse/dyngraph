"""Bind BOTH literal ordered Tree insertions and source-derived hierarchy outputs."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_deletion_decoding_binding as preceding
MODULES=['SourceOrderedInsertionMemory','SourceOrderedChildrenConsistency','SourceOrderedTreeChildMemory','SourceOrderedTreeHierarchy']

def products():
    previous=(FORMAL/'DELETION_DECODING_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous semantic iterator/frame/candidate binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        source=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots+=['LNF.Reducible.DfsD3.'+name for name in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',source,re.M)]
    require(len(roots)==len(set(roots))==22,'Ordered hierarchy root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':74,'checked_previous_decoding_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{name:hashlib.sha256((FORMAL/'LNF/Reducible'/(name+'.lean')).read_bytes()).hexdigest() for name in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'Raw deletion pending locate uses ordered Tree methods. Previous candidate hierarchy proof covered default append only. Derive exact first/index+1 ordered outputs, current child/parent consistency and remove/ordered-add hierarchy from SAME mutations before complete selector/pending composition. No runtime expansion.',
        'insert_index':'OrderedTreeIndex records first index0 or actual successful arrayFirstIndex previous value plus1. Exact output take(index)++[target]++drop(index) follows actual arrayInsertAt/orderedTreeInsert. Successful absent previous normal execution remains impossible; no invented index/order.',
        'child_rows':'Actual root_succ insertion is separate from succ[root], derives a foreign child frame. Virtual branch retains current succ field/read, remove target, second current succ re-read and actual first/index+1 insertion. Real branch retains root-row removal, current source-row lookup/insertion and actual parent assignment. Both methods and all branches kept.',
        'consistency':'Exact orderedAddCoreChildren/orderedAddNodeChildren outputs retain ordered payloads. Permutation to existing guarded add baseline is used only to derive membership/uniqueness, not unchanged order. Virtual remove success derives before root-row target membership; header unparented guard derives logical target parent=root. No AFTER consistency/unique/parent certificate.',
        'parent_level':'Actual array operations and current parent write derive complete next parent dictionary view/address/overwrite. Actual default guards retained; BEFORE nil root separates optional level dictionary for parent write. Root nil and optional level typing derive. Parent None VALUES intentional, no parent NoNilDictionary.',
        'hierarchy':'Actual ordered callee derives AFTER GraphHierarchy, encoded ordered children, current parent reads/consistency/unique/rootNil/level and field-owner observations from BEFORE semantic hierarchy/storage. Remove/ordered-add composition derives semantic old parent/canonical root from actual reads and final root field. AFTER hierarchy/state/owner/label/oracle certificate absent.',
        'before_domain':'Current GraphHierarchy/maintained storage and semantic source/target/root call operands. Header derives unparented target. Complete raw deletionLocateCandidate/SourceLocateNextTriggerRun must still derive selected trigger/parent labels from current vc/predecessor/root reads; caller source numeric operands are not silently certified after selection.',
        'desired_after_owner_field_root_frame_decoder_hierarchy_nil_parent_map_oracle_certificate_assumed':False,
        'knownSelected_or_future_label_certificate_assumed':False,'selector_correctness_assumed':False,'Jungle_acyclicity_or_correctness_inferred_from_consistency':False,
        'ordered_payload_unchanged_claimed':False,'all_children_cleared_claimed':False,'parent_NoNilDictionary_claimed':False,
        'SourceOuterReads_previously_discharged':['childField','parentField','parentTyped','levelTyped','reverseTyped','rootRead'],
        'SourceOuterReads_new_partial_contributions':['childCells/childValues/parentReads/consistent/unique/rootNil/levelTyped: actual BOTH ordered-method and remove/ordered-add AFTER hierarchy in stated BEFORE semantic callee domain'],
        'SourceOuterReads_residual':['actual raw selector returned trigger/parent label decoding and complete locate/pending hierarchy composition','full legal complete-history childCells/childValues/parentReads/consistent/unique/rootNil','intervalCells/intervalValues/reverseRead','nilOnlyRoot complete semantic histories','bindings: interleaved root-list/reverse/cursor/frame/control label coverage and caller specialization'],
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,'whole_snapshot_binding_closed':False,'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'ORDERED_HIERARCHY_REVIEW.md reviews WHOLE D3/snapshot and all17 fields before any further dependency. All187 scopes retained; entire proof/scope/review required for promotion, statuses not permanently frozen. Both papers incomplete, Goal active/reducible first.',
        'next_scope':'Decode actual deletionLocateCandidate trigger/parent from BEFORE vc/predecessor/root data without knownSelected/future label certificate; compose actual cached read/remove/ordered-add/LCA and pending hierarchy. Then derive legal interleaved root-list/reverse/cursor/control labels and whole deletion/accepted caller child/clock/Jungle domain. Snapshot binding next, D1/D2/configuration/repair/caller correctness after.',
        'preserved_residual':'Original selector/shortcut/repair/raw-bound refutations/corrections/retractions/checks/caps; wider initialization/nonvirtual/fresh/incoming/env/enumeration/implicit-error/existence/termination/driver domains, old-row/detached-alias/bitwise/native-order/UF/physical/cost/cache/math/evidence/irreducible scopes, supplementary two prior17/17 successes and failures.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'ORDERED_HIERARCHY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'Literal ordered Tree hierarchy binding differs')
    print('Immutable7f21 whole source templates and74 prior bindings passed;22 ordered-hierarchy roots matched;raw selector labels andwhole scopes partial')
if __name__=='__main__':main()
