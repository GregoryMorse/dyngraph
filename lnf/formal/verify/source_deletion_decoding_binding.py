"""Bind actual deletion iterator/node decoding, semantic frames and candidate hierarchy."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_deletion_frame_nodes_binding as preceding
MODULES=['SourceDeletionIteratorDecoding','SourceDeletionCandidateHierarchy','SourceDeletionCursorDecoding','SourceDeletionDecodedFrameMemory','SourceDeletionDecodedFrameEntry','SourceDeletionDecodedFrameStack','SourceDeletionDecodedNextCandidate']

def products():
    previous=(FORMAL/'DELETION_FRAME_NODES_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous deletion frame/phase binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        source=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots+=['LNF.Reducible.DfsD3.'+name for name in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',source,re.M)]
    require(len(roots)==len(set(roots))==32,'Deletion semantic decoding root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':73,'checked_previous_frame_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{name:hashlib.sha256((FORMAL/'LNF/Reducible'/(name+'.lean')).read_bytes()).hexdigest() for name in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'Integer-u format alone does not decode logical nodes or produce candidate AFTER child hierarchy. Decode SAME source native/reverse reads from BEFORE node-bearing containers, derive current parent/root, and combine actual next/reparent/private/push operations with semantic frame labels. No runtime expansion.',
        'native_source':'Every actual deletionIteratorSource branch retained: candidate root uses reverse keys, candidate real node uses graph row, noncandidate membership/root tests choose graph/root_succ/current child row. Actual field/subscript and sourceRebuildIterable reads identify current encoded contents. Root list is separate from child dictionary root array.',
        'native_next':'Actual source slot0, sourceRebuildIterable and current indexed yield produce list membership and logical node/label; actual source next advance retained. No knownNext, chosen child or AFTER decoder premise.',
        'reverse_next':'deletionReverseScan reads CURRENT reverse integer value and pre, tests key=pre, then re-reads the yielded reverse value. Decoder follows exact scan/skip recursion using BEFORE all-key reverse node-value coverage. Does not infer negative-key coverage from Nat-index clock.reverseRead.',
        'cursor_allocation':'Actual fresh private21 native/reverse cursor allocation produces mode/source reads and decoding data on its output heap. Old source objects preserved by actual allocation, so encoded source payload/typed reverse dictionary derive. Immediate actual next then decodes. Full interleaved-history cursor container coverage is not inferred.',
        'candidate_hierarchy':'Actual current pred field/read decodes old parent via BEFORE GraphHierarchy; actual TreeRemoveHeader virtual_root read derives canonical root. SAME default remove/add yields constructed reparentedHierarchy, child-parent consistency, uniqueness, parent reads/root nil/optional level. Actual pending write/new private frame allocation/private22 stack append derive Tree frames and final hierarchy/root field. All graph absent/visited/push and tree skip/push branches retained.',
        'semantic_frames':'DeletionDecodedFrameMemory records N-valued witnesses, not integer format alone. Actual label(node) frame/stack/push allocation constructs witnesses. SAME primitive/non-u stores and entry/pending/candidate/finish transport previous witnesses and actual cursor ownership. Candidate new child witness is provided by actual next decoding; arbitrary integer child membership is not assumed.',
        'joint_step':'Actual reachable u and iter reads derive source node and cursor owner. Actual next produces child node, then actual candidate produces AFTER hierarchy and semantic frame memory. All outputs are derived. Current semantic cursor contents and graph hierarchy are ordinary BEFORE inputs; allocation derives cursor contents, but legal interleaved-history coverage remains open.',
        'before_domain':'Maintained storage, current GraphHierarchy and root field, semantic frame/cursor BEFORE data and actual private stack role. Native source uses before GraphInputReads/encoded child rows and explicit encoded root_succ list. Reverse source uses BEFORE every integer-key successful integer value being a logical node label. Full constructor/update/restore reachability of root-list/reverse/cursor coverage and normal caller domains remains separate.',
        'desired_after_owner_field_root_frame_decoder_hierarchy_nil_parent_map_oracle_certificate_assumed':False,
        'integer_format_is_semantic_node_membership':False,'terminal_empty_frame_property_counted_as_semantic_loop_closure':False,
        'all_children_cleared_claimed':False,'selector_correctness_assumed':False,'parent_NoNilDictionary_claimed':False,
        'SourceOuterReads_previously_discharged':['childField','parentField','parentTyped','levelTyped','reverseTyped','rootRead'],
        'SourceOuterReads_new_partial_contributions':['bindings: actual source/child node decoding and semantic frame provenance in stated BEFORE domain','childCells/childValues/parentReads/consistent/unique/rootNil/levelTyped: actual candidate AFTER hierarchy in stated BEFORE domain'],
        'SourceOuterReads_residual':['ordered-selector AFTER hierarchy','full legal complete-history childCells/childValues/parentReads/consistent/unique/rootNil','intervalCells/intervalValues/reverseRead','nilOnlyRoot complete semantic histories','bindings: legal interleaved cursor source label coverage, operand/environment and caller specialization'],
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,'whole_snapshot_binding_closed':False,'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'DELETION_DECODING_REVIEW.md reviews WHOLE D3/snapshot and all17 fields before any further dependency. All187 original scopes retained; entire scope/proof/review required for promotion, statuses not permanently frozen. Both papers incomplete, Goal active/reducible first.',
        'next_scope':'Derive BOTH actual first/after ordered-selector child hierarchy/consistency from current reads and insert/remove operations. Derive current root-list/reverse/cursor encoded-node coverage through actual constructor/update/restore/interleaved operations, then complete deletion/accepted caller child/clock/Jungle composition. Snapshot binding next, D1/D2/configuration/repair/caller correctness after.',
        'preserved_residual':'Broader initializers/fresh/nonvirtual/incoming/node/env/enumeration domains, implicit errors/existence/termination/driver continuation, old-row/detached-alias/bitwise/native-order/UF/physical/cost/cache/math/evidence/irreducible scopes; original selector/shortcut/repair/raw-bound refutations/corrections/retractions/checks/caps; supplementary prior17/17 observations, failed-bwrap and unchanged256MiB archive failure.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'DELETION_DECODING_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'Deletion semantic decoding binding differs')
    print('Immutable7f21 whole source templates and73 prior bindings passed;32 deletion-decoding roots matched;whole scopes andinterleaved legal domains partial')
if __name__=='__main__':main()
