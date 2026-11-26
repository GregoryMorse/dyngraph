"""Bind actual constructor/complete-call dictionary typing; nil values remain semantic."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_caller_tree_fields_binding as preceding
MODULES = ['SourceCallerDictionaryTypes','SourceCallerDfsDictionaryTypes','SourceCallerConstructorDictionaryTypes','SourceCallerEndpointDictionaryTypes','SourceCallerCrosscheckDictionaryTypes','SourceCallerWholeDictionaryTypes','SourceCallerDictionaryTypeHistory']

def products():
    previous = (FORMAL/'CALLER_TREE_FIELDS_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Prior complete constructor/caller/Tree binding differs')
    frozen = json.loads(previous)['frozen_sources']
    for path, sha in frozen.items():
        require(hashlib.sha256((REPO/path).read_bytes()).hexdigest() == sha, 'Frozen source differs: '+path)
    roots = []
    for module in MODULES:
        text = (FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',text,re.M)]
    require(len(roots) == len(set(roots)) == 38, 'Dictionary-type root count differs')
    return (json.dumps({
        'schema_version':1, 'claim_id':'red:inline:dfs_d3', 'shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':69, 'checked_previous_tree_fields_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen, 'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{n:hashlib.sha256((FORMAL/'LNF/Reducible'/(n+'.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots':roots,
        'finite_necessary_dependency':'SourceOuterReads parentTyped/reverseTyped must follow actual constructor and complete calls. Dictionary type preserves receiver kind despite changing contents/order; attributes and owner metadata alone are insufficient. Reuse actual literal primitive/history/run relations; no runtime layer.',
        'source_operation_review':{
            'Tree_add_node':'Actual child-list allocate, succ/pred writes and virtual-root child append; default false depth/check reads. No fresh/nonvirtual-node guard is invented.',
            'add_node_dfs':'Tree node addition, virtual edge append, interval allocate/write, reverse writes, root interval slot write and final reverse write; no dummy graph.',
            'constructors':'Actual init/root/d tuple, LNF/root/l tuple, two singleton graph set/dictionary allocations, outer tuple. Types are outputs from actual allocation.',
            'endpoint_bodies':'Actual paired graph stores/deletes, DFS add/remove and LNF add/remove; current memory follows source operations; ordered/repeated endpoints retained.',
            'DFS_and_binder':'Full actual insertion history and deletion effect history; actual classifier/subtree/capture, full DFS, whole LNF callback and optional own restore/rethrow. Existing ordinary BEFORE normal payload/Jungle domains remain explicit.',
            'LNF_callbacks':'Actual allocation/dictionary/array/set effects, count/header/kind writes/deletes, insertion self/probe/apply/error and deletion moved/repair/commit/dispatcher/rejection paths. No accepted verdict or decoded desired parent map.',
            'crosschecks':'Own capture, full replay DFS, mutable offline oracle, own restore, deletion remove/reinsert and verdict/diagnostic. BEFORE storage derives all intermediate memory; no supplied AFTER type/frame.',
            'complete_call_history':'ONLY modeled complete root1 insertion/deletion calls, including returned/error/diagnostic outcomes. Caller source reads remain explicit; no arbitrary primitive history or driver exception-continuation claim.'},
        'derived_current_types':'Actual root1 constructor plus complete calls derives current parent and reverse dictionary types, None-key lookup absence, actual ParentDictionaryView with current entries/order/address and constructor-derived pred field reference. Contents and order may change.',
        'nil_distinction':'None KEY absence is a dictionary-kind consequence. Parent virtual-root0 intentionally contains None VALUE. NoNilDictionary forbids None VALUES and is not asserted for parent dictionary. rootNil/nilOnlyRoot are semantic invariants, not inferred from types.',
        'domain_review':'Actual Tree.add_node has no fresh/nonvirtual guard. Actual real Tree.remove_edge guard tests child membership and nonvirtual source, not nonvirtual target. Malformed child lists can permit writing parent0. Child-parent consistency/root nil/nonvirtual-child/legal-call domain must be derived; typing is insufficient.',
        'SourceOuterReads_newly_discharged':['parentTyped','reverseTyped'],
        'SourceOuterReads_previously_discharged':['childField','parentField','rootRead','levelTyped'],
        'SourceOuterReads_residual':['childCells','childValues','parentReads','consistent','unique','rootNil','intervalCells','intervalValues','reverseRead','nilOnlyRoot','bindings'],
        'layout_qualification':'Parent/reverse addresses and actual callee layout must match constructor roles. Root label0 and ordinary endpoint/env bindings retained. Parent view contains actual contents, no semantic decoding certificate.',
        'desired_current_after_type_frame_owner_parent_map_oracle_certificate_assumed':False,
        'unchanged_dictionary_contents_or_order_assumed':False,
        'parent_NoNilDictionary_claimed':False,
        'unrestricted_primitive_history_or_dummy_graph_used':False,
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'whole_D3_closed':False, 'whole_snapshot_binding_closed':False,
        'review':'CALLER_DICTIONARY_TYPES_REVIEW.md reviews the whole D3/snapshot statement and exact17-field domain before another dependency. Whole statuses can advance after entire scope/proof/review, not root growth.',
        'next_scope':'Derive semantic rootNil/nilOnlyRoot through actual constructor/nonvirtual-child/parent-consistency guards and legal complete calls, then child/clock/Jungle normal inputs. Snapshot next, then D1/D2/configuration/repair/caller correctness.',
        'preserved_residual':'Broader initializers, normal graph enumeration/real-child/incoming/freshness/bindings, source existence/termination/implicit errors/driver continuation, old-row/detached-alias/bitwise/native order/UF/native physical/cost/cache/math/evidence/irreducible scopes; original selector/shortcut/repair/raw-bound refutations/corrections/retractions and all frozen checks/caps.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true'); parser.add_argument('--check',action='store_true')
    args=parser.parse_args(); data=products(); path=FORMAL/'CALLER_DICTIONARY_TYPES_SOURCE_BINDING.json'
    if args.write: path.write_bytes(data)
    else: require(path.read_bytes()==data,'Constructor/complete-call dictionary-type binding differs')
    print('Immutable7f21 whole constructor/Tree/DFS/caller/restore/LNF templates and69 prior bindings passed;38 dictionary-type roots matched;whole scopes partial')
if __name__=='__main__': main()
