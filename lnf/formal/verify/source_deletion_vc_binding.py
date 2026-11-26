"""Bind actual real-node vc construction and predecessor data transport."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_selector_labels_binding as preceding
MODULES=['SourceDeletionPredecessorReads','SourceDeletionNodeDomain','SourceDeletionSubtreeNodeDomain','SourceDeletionSubtreeSelectorDomain']

def products():
    previous=(FORMAL/'SELECTOR_LABELS_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous raw selector binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        source=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots+=['LNF.Reducible.DfsD3.'+name for name in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',source,re.M)]
    require(len(roots)==len(set(roots))==14,'Real-node vc/predecessor root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':76,'checked_previous_selector_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{name:hashlib.sha256((FORMAL/'LNF/Reducible'/(name+'.lean')).read_bytes()).hexdigest() for name in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'Raw selector requires real semantic vc members and current predecessor rows. Generate vc from SAME literal subtree traversal and transport graph data using actual effects and BEFORE caller constructor/restore registry; compose generated domain with next selector. No new runtime layer.',
        'vc_generation':'Actual private23 visit/private24 vc allocations, pop-last, native add with arbitrary computed enumeration, current child field/row/array read and visit extend. Root-nil and encoded child consistency derive nonvirtual child labels. Actual finite loop generates encoded real vc; coverage/exact region/termination not claimed.',
        'vc_removal':'Actual remove/discard membership transports real labels and subset, including absent-discard no-op. No enumeration order or all nodes deleted assumption. Primitive result must still be composed through complete interleaved phases.',
        'predecessor_transport':'BEFORE GraphCellRegistry derives dictionary and set roles from actual semantic row reads. Actual GraphPayloadFrame yields AFTER graph payload/encoded reads. Instantiate from SourceJointCallerMemory predecessor registry across complete deletion; actual DFS restore frame also transports semantic reads. Initial current semantic GraphInputReads domain remains explicit.',
        'subtree_selector':'Actual subtree derives current storage/hierarchy/root/predecessor reads and encoded vc; SAME raw selector yields a real selected trigger and AFTER hierarchy/root. No vc/AF decoder or knownSelected certificate. BEFORE hierarchy/nonvirtual target/current semantic predecessor data remain explicit; whole top-level window/selector/outer-loop domain composition remains.',
        'desired_after_owner_field_root_frame_decoder_hierarchy_nil_parent_map_oracle_certificate_assumed':False,
        'knownSelected_or_future_label_certificate_assumed':False,
        'selector_correctness_or_score_region_optimality_assumed':False,
        'Jungle_acyclicity_correctness_inferred_from_consistency':False,
        'subtree_coverage_or_termination_or_native_enumeration_order_claimed':False,
        'SourceOuterReads_previously_discharged':['childField', 'parentField', 'parentTyped', 'levelTyped', 'reverseTyped', 'rootRead'],
        'SourceOuterReads_new_partial_contributions':['bindings: source-generated real vc and remove/discard subset; current encoded predecessor data transport', 'childCells/childValues/parentReads/consistent/unique/rootNil/rootRead: actual subtree preserves before hierarchy; next raw selector derives changed hierarchy/root'],
        'SourceOuterReads_residual':['legal constructor/update/restore/current semantic predecessor and initial hierarchy specialization', 'root-list/reverse/cursor/control/LCA r/nextRoot coverage through interleaved phases', 'full entry/pending/next/candidate/finish/body/while/deletion/accepted caller child/parent/Jungle correspondence', 'intervalCells/intervalValues/reverseRead exact clock semantics', 'nilOnlyRoot complete legal histories and caller bindings'],
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,
        'whole_snapshot_binding_closed':False,
        'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'DELETION_VC_REVIEW.md reviews WHOLE D3/snapshot and all17 fields before further dependency. All187 exact scopes retained; promotion requires entire proof/scope/review. Both papers incomplete, Goal active/reducible first.',
        'next_scope':'Compose actual vc subset/preservation through all entry/pending/next/candidate/finish/body/while phases and derive interleaved root-list/reverse/current cursor/control labels including LCA returned root. Reuse constructor/restore/caller storage and current semantic graph/hierarchy transport. Whole D3 review before layers; snapshot next, D1/D2/configuration/repair/caller correctness after.',
        'preserved_residual':'Original selector/shortcut/repair/raw-bound refutations/corrections/retractions/proofs/checks/caps, wider initialization/nonvirtual/fresh/incoming/env/enumeration/implicit-error/existence/termination/driver domains, old-row/detached-alias/bitwise/native-order/UF/physical/cost/cache/math/evidence/irreducible scopes, supplementary prior successes/failures.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'DELETION_VC_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'Real-node vc/predecessor binding differs')
    print('Immutable7f21 whole source templates and76 prior bindings passed;14 real-node-vc/predecessor roots matched;whole scopes andlegal-history domains partial')
if __name__=='__main__':main()
