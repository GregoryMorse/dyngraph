"""Bind actual raw selector node labels and complete locate/pending hierarchy."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_ordered_hierarchy_binding as preceding
MODULES=['SourceSelectorLabelPrimitives','SourceSelectorNodeDecoding','SourceSelectorHierarchyComposition','SourceSelectorPrivateDataFrames','SourceSelectorPendingHierarchy']

def products():
    previous=(FORMAL/'ORDERED_HIERARCHY_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous ordered Tree hierarchy binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        source=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots+=['LNF.Reducible.DfsD3.'+name for name in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',source,re.M)]
    require(len(roots)==len(set(roots))==14,'Raw selector label/hierarchy root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':75,'checked_previous_ordered_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{name:hashlib.sha256((FORMAL/'LNF/Reducible'/(name+'.lean')).read_bytes()).hexdigest() for name in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'Ordered method hierarchy needs raw selected trigger/parent labels. Derive them from literal vc/predecessor/root data and complete tuple/minimum computation; compose actual cache/read/remove/ordered-add/LCA and all pending branches. No future selected-label certificate or runtime layer.',
        'raw_selector':'Actual integer decode of encoded before vc sets; current predecessor lookup/set decode and root fallback; vc membership filter, local earliest/read/max/default, score lists/minimum and candidate tuple generation retained. Parent None filtering occurs AFTER actual pre and tail reads as frozen source. Numeric field/comparison behavior is unchanged; no optimum/region correctness inferred.',
        'minimum':'Actual fold chooses current or candidate according to SAME bool comparison. BEFORE candidate properties transport to selected row; properties of raw score/tuple outputs derive through the actual recursion, not assumed AFTER selection.',
        'labels':'Chosen trigger is a BEFORE vc node; chosen parent derives current predecessor/root candidate list. BEFORE vc nodes are encoded and nonvirtual; predecessor GraphInputReads supplies current encoded real rows. No knownSelected, returned decoder, label or chosen parent input.',
        'cache_and_locate':'Actual fresh unused cache allocation derives current graph/vc/root/hierarchy via old-object and Tree frames. Decoded actual selected tuple specializes current integer parent read, remove/BOTH first-or-after add and readonly LCA. AFTER hierarchy/root and sole-nil parent contents derive; actual returned nextRoot is retained but semantic nextRoot/r label not newly certified.',
        'pending':'Complete none/different/lastChild/locate branches retain actual private clear, optional ci-window write, raw selector, trigger/r stores. Actual attribute-write object-kind separation derives current predecessor/vc data after clear; Tree frames and original source effects transport hierarchy/root/owners. No desired after state or unchanged active payload.',
        'before_domain':'Current encoded vc set of real N nodes, predecessor GraphInputReads, root field, maintained storage and GraphHierarchy, private frame/window roles; parent sole-nil input for nil conclusion. All are ordinary BEFORE inputs. Construction/legal update/restore/interleaved history must derive them; raw normality/types/owners alone do not establish them.',
        'desired_after_owner_field_root_frame_decoder_hierarchy_nil_parent_map_oracle_certificate_assumed':False,
        'knownSelected_or_future_label_certificate_assumed':False,'selector_correctness_or_score_region_optimality_assumed':False,'Jungle_acyclicity_correctness_inferred_from_consistency':False,
        'returned_LCA_nextRoot_or_optional_r_trigger_control_labels_closed':False,'all_children_cleared_claimed':False,'parent_NoNilDictionary_claimed':False,
        'SourceOuterReads_previously_discharged':['childField','parentField','parentTyped','levelTyped','reverseTyped','rootRead'],
        'SourceOuterReads_new_partial_contributions':['bindings: actual raw selected trigger/parent labels from BEFORE data','childCells/childValues/parentReads/consistent/unique/rootNil/levelTyped/rootRead/nilOnlyRoot: complete actual locate/pending hierarchy and parent nil in BEFORE domain'],
        'SourceOuterReads_residual':['constructor/update/restore/interleaved legal-history vc/predecessor/root-list/reverse/cursor/control encoded-node coverage','full body/while/deletion/accepted caller child/parent/Jungle correspondence','intervalCells/intervalValues/reverseRead exact clock semantics','nilOnlyRoot complete legal histories','bindings: LCA returned root/control labels and caller specialization'],
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,'whole_snapshot_binding_closed':False,'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'SELECTOR_LABELS_REVIEW.md reviews WHOLE D3/snapshot and all17 fields before any further dependency. All187 exact scopes retained; promotion requires entire proof/scope/review, statuses not permanently frozen. Both papers incomplete, Goal active/reducible first.',
        'next_scope':'Derive real-node vc/subset and predecessor/root-list/reverse/cursor/control label domains through actual constructor/update/restore and interleaved phases; compose complete entry/pending/next/candidate/finish/body/while and legal caller child/clock/Jungle. Reuse actual raw selector/locate/pending closures; snapshot next, D1/D2/configuration/repair/caller correctness after.',
        'preserved_residual':'Original selector/shortcut/repair/raw-bound refutations/corrections/retractions/proofs/checks/caps, wider initialization/nonvirtual/fresh/incoming/env/enumeration/implicit-error/existence/termination/driver domains, old-row/detached-alias/bitwise/native-order/UF/physical/cost/cache/math/evidence/irreducible scopes, supplementary prior successes/failures.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'SELECTOR_LABELS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'Raw selector label/locate/pending hierarchy binding differs')
    print('Immutable7f21 whole source templates and75 prior bindings passed;14 selector-label roots matched;whole scopes andlegal-history domains partial')
if __name__=='__main__':main()
