"""Bind actual constructor/Tree guards/own restore/literal insertion nil values."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_caller_dictionary_types_binding as preceding
MODULES = ['SourceCallerParentNil','SourceCallerNodeParentNil','SourceCallerConstructorParentNil','SourceCallerTreeParentNil','SourceCallerRestoreParentNil','SourceCallerInsertionRootNil']

def products():
    previous=(FORMAL/'CALLER_DICTIONARY_TYPES_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous constructor/complete-call type binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        text=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',text,re.M)]
    require(len(roots)==len(set(roots))==38,'Parent-nil root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':70,'checked_previous_dictionary_types_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{n:hashlib.sha256((FORMAL/'LNF/Reducible'/(n+'.lean')).read_bytes()).hexdigest() for n in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'SourceOuterReads rootNil/nilOnlyRoot are semantic parent-value requirements. Previous dictionary types/None-key exclusion/current parent view do not imply them. Derive actual constructor nil data, literal Tree guards/mutations and own saved restore. Reuse existing hierarchy/source proofs; no runtime layer.',
        'nil_distinction':'ParentNilContents permits EXACT sole None VALUE at virtual root; integer dictionary None KEY absence is separate. Parent NoNilDictionary is not asserted.',
        'constructor':'Actual empty Tree parent literal, actual init_dfs allocation frames, root/d tuple and actual DFS node/clock tail, LNF/root/l tuple, both graph allocations and outer tuple derive nil parent0 and no other integer nil entry. Real caller root!=0 required; root1 follows. No dummy graph before construction.',
        'Tree_node_add':'SAME source child allocate/write, root RHS, pred read/write and child append compute actual parent contents/order without freshness/desired after map. Nonvirtual node condition is an explicit legal domain dependency; Tree.add_node itself has NO fresh/nonvirtual guard.',
        'Tree_node_clock_tail':'Current clock roles derive disjoint interval-store/reverse-write/slot frames protecting actual parent dictionary. Actual contents change at added node; no after frame assumed.',
        'Tree_edge_add':'Literal pred[target]!=virtual_root guard reads integer parent; nil root anchor derives target!=root. Actual core returns/append/remove/write produces current sole-nil result. Default false depth/check domain retained.',
        'Tree_node_remove':'Literal short-circuit guard cannot accept nil virtual-root parent. Actual source guard derives node!=root; dictionary deletes and array removal derive sole-nil output. No extra root guard added to source.',
        'Tree_edge_remove':'Membership alone does not exclude virtual-root target. Current GraphHierarchy child-parent consistency/rootNil plus literal membership derives target parent/source and target!=root; actual core yields nil output. BEFORE hierarchy remains conditional, AFTER hierarchy/nil map not supplied.',
        'own_restore':'Actual original parent payload is extracted from BEFORE snapshot reads and nil semantics; actual probe/restore, rollback/withdrawal, deletion binder rejection, both mutable crosschecks and whole deletion rejection derive same saved data/Tree reference then recover nil VALUES at actual parent address. Generic transfer lemma uses derived after data only inside source results. No probe/apply idempotence/accepted oracle.',
        'literal_insertion':'SAME before normal Jungle/child/clock source domain derives startup, mutable body and final current hierarchy; both early return and active suffix output actual nil root parent and virtual-root read. Caller adapter derives metadata from ordinary before storage. No final hierarchy certificate.',
        'closed_domain_clauses':'Constructor nil anchor and sole-nil values; guarded node/edge nil preservation in exact before domain; own restore semantic nil recovery; normal literal insertion root nil output. Decoded parent reads plus derived concrete nil semantics yield rootNil/nilOnlyRoot by label injectivity.',
        'SourceOuterReads_previously_discharged':['childField','parentField','parentTyped','levelTyped','reverseTyped','rootRead'],
        'SourceOuterReads_partially_discharged':['rootNil','nilOnlyRoot'],
        'SourceOuterReads_residual':['childCells','childValues','parentReads','consistent','unique','rootNil across all accepted/legal calls','intervalCells','intervalValues','reverseRead','nilOnlyRoot across all accepted/legal calls','bindings'],
        'exact_scope':'Actual default constructors/root1 and finite normal source calls; guarded additions require node!=virtual root; removal edge needs existing semantic child-parent hierarchy; restore starts from ordinary original snapshot/parent data. Complete legal accepted deletion graph-entry child clearing, registration, arbitrary normal history nil/child/clock/Jungle preservation NOT closed.',
        'desired_current_after_owner_type_frame_nil_parent_map_state_oracle_certificate_assumed':False,
        'unchanged_parent_contents_or_order_assumed':False,'parent_NoNilDictionary_claimed':False,
        'unguarded_root0_addition_claimed_safe':False,'unrestricted_primitive_history_or_dummy_graph_used':False,
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,'whole_snapshot_binding_closed':False,'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'CALLER_PARENT_NIL_REVIEW.md reviews WHOLE paper D3/snapshot and exact17 requirements BEFORE another dependency. All187 retained; statuses may advance after ENTIRE scope/proof/review. Both papers incomplete, Goal active/reducible first.',
        'next_scope':'Actual deletion graph-entry child clear and reparent parent-read/nonvirtual-child guard nil transport, then complete registration/accepted-deletion/legal child domain and exact clock/Jungle normal bridge. Snapshot next, then D1/D2/configuration/repair/caller correctness.',
        'preserved_residual':'Broader initializers, normal graph enumeration/real-child/incoming/freshness/bindings, existence/termination/implicit errors/driver continuation, old-row/detached-alias/bitwise/native order/UF/native physical/cost/cache/math/evidence/irreducible scopes; selector/shortcut/repair/raw-bound refutations/corrections/retractions and original checks/caps.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'CALLER_PARENT_NIL_SOURCE_BINDING.json'
    if args.write: path.write_bytes(data)
    else: require(path.read_bytes()==data,'Actual constructor/Tree/restore/insertion nil-value binding differs')
    print('Immutable7f21 whole constructor/Tree/DFS/caller/restore/LNF templates and70 prior bindings passed;38 parent-nil roots matched;whole scopes partial')
if __name__=='__main__': main()
