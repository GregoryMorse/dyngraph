"""Bind literal deletion live clearing, candidate/selector and entry nil semantics."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_caller_parent_nil_binding as preceding
MODULES=['SourceDeletionParentNilPrimitives','SourceDeletionClearParentNil','SourceDeletionCandidateParentNil','SourceDeletionEntryParentNil','SourceDeletionEntryNilComposition']

def products():
    previous=(FORMAL/'CALLER_PARENT_NIL_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous actual parent nil binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        text=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots+=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',text,re.M)]
    require(len(roots)==len(set(roots))==24,'Deletion entry nil root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':71,'checked_previous_parent_nil_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{n:hashlib.sha256((FORMAL/'LNF/Reducible'/(n+'.lean')).read_bytes()).hexdigest() for n in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'Previous constructor/Tree/own-restore nil values do not compose active deletion entry. Literal graph-entry clear needs actual captured/current child decoding and next hierarchy; candidate/selector need current integer-parent guards. Reuse actual logical source operations and hierarchy/frames, no runtime layer.',
        'literal_clear':'SourceDeletionClearRun retains current live array receiver and CURRENT read at increasing index; SAME Tree removal constructs next heap/hierarchy, recursively decoding selected children from current encoded arrays. Shrinking-list skips are retained. No all-children-cleared, fixed before list or desired final decoder/tree.',
        'clear_root':'Nonempty clear derives source root parameter from actual TreeRemoveHeader virtual_root read; exhausted clear derives unchanged heap. Arbitrary clear root parameter is not assumed canonical.',
        'candidate':'Every graphAbsent/graphVisited/treeSkip/treePush/graphPush branch retained. Actual integer parent read excludes sole-nil virtual target without child/selector correctness; SAME remove/add/private pending write/fresh push yields nil values. No desired final parent/hierarchy.',
        'ordered_selector':'Both first/after ordered insertion directions, virtual/real branches and exact root-list/succ remove/re-read/insertion retained. Actual selector cache allocation, current parent/reverse reads, remove, ordered add and readonly LCA derive nil. Selector correctness is NOT inferred or assumed; original refutation remains.',
        'entry_tail':'Actual foreign-owned vc set removal derives full Tree frame; current capture derives actual child address. Clear derives next hierarchy/sole-nil dictionary; actual iterator allocation preserves it. Actual tree branch iterator allocation also retains nil.',
        'complete_entry':'Actual ready and enter branches retain visited insertion, optional timestamp, mode write, clear/iterator tail and iterator write. Private roles are BEFORE provenance inputs; current owners, root/field/hierarchy/nil outputs follow SAME operations and prior source effects. No AFTER metadata certificate.',
        'before_domain':'Ordinary current GraphHierarchy encoded child/parent/unique/root/level domain and same-layout storage; actual vc24/visited/private-frame roles and node label matches. These are explicit BEFORE inputs, to be derived/composed from legal source constructor/full histories. Candidate/selector nil proof uses only actual current parent dictionary, pred reference and integer reads, without desired semantic forest.',
        'nil_distinction':'ParentNilContents tracks None VALUES and permits sole virtual-root nil. None KEY typing is separate. Parent NoNilDictionary never asserted. Source.add_node virtual-root exclusion is NOT invented as a guard.',
        'SourceOuterReads_previously_discharged':['childField','parentField','parentTyped','levelTyped','reverseTyped','rootRead'],
        'SourceOuterReads_partially_discharged':['childCells/childValues/consistent/unique/rootNil for actual clear/entry in stated BEFORE domain','nilOnlyRoot for actual clear/entry/candidate/selector in stated BEFORE domain'],
        'SourceOuterReads_residual':['full legal complete-history childCells','childValues','parentReads','consistent','unique','rootNil','intervalCells','intervalValues','reverseRead','nilOnlyRoot','bindings'],
        'desired_after_owner_field_root_frame_decoder_hierarchy_nil_parent_map_oracle_certificate_assumed':False,
        'all_children_cleared_claimed':False,'selector_correctness_assumed':False,'parent_NoNilDictionary_claimed':False,
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,'whole_snapshot_binding_closed':False,'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'DELETION_PARENT_NIL_REVIEW.md reviews WHOLE D3/snapshot and all17 fields before further dependency. All187 preserved; entire scope/proof/review required for promotion, statuses not permanently frozen. Both papers incomplete, Goal active/reducible first.',
        'next_scope':'delHybridDFS pending/next/candidate/finish/while semantic nil/child-domain composition from actual reachable frame/cursor/stack data, derive decoded nodes/private owners without future certificates. Then whole accepted deletion/complete legal caller child/clock/Jungle bridge. Snapshot next, D1/D2/configuration/repair/caller correctness after.',
        'preserved_residual':'Broader initializers, fresh/nonvirtual/incoming/node/enumeration/env domains, implicit errors/existence/termination/driver continuation, old-row/detached-alias/bitwise/native-order/UF/physical/cost/cache/math/evidence/irreducible scopes; original selector/shortcut/repair/raw-bound refutations/corrections/retractions/checks/caps/supplementary17/17/failed JSON.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'DELETION_PARENT_NIL_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'Literal deletion clear/candidate/selector/entry nil binding differs')
    print('Immutable7f21 whole dfs/Tree/node/selector/caller/restore/LNF templates and71 prior bindings passed;24 deletion-nil roots matched;whole scopes partial')
if __name__=='__main__':main()
