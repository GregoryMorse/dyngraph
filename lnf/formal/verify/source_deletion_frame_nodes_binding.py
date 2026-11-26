"""Bind reachable deletion frame format/owners and actual next/pending/finish phases."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_deletion_parent_nil_binding as preceding
MODULES=['SourceDeletionFrameNodeMemory','SourceDeletionFrameNodeEntry','SourceDeletionFrameNodeStack','SourceDeletionFrameNodeLoop','SourceDeletionPhaseTreeFrames']

def products():
    previous=(FORMAL/'DELETION_PARENT_NIL_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous deletion entry/nil binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        source=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots+=['LNF.Reducible.DfsD3.'+name for name in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',source,re.M)]
    require(len(roots)==len(set(roots))==24,'Deletion frame/phase root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':72,'checked_previous_deletion_nil_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{name:hashlib.sha256((FORMAL/'LNF/Reducible'/(name+'.lean')).read_bytes()).hexdigest() for name in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'The literal active deletion entry proof needs reachable frame/private cursor metadata to compose pending/next/finish without future ownership certificates. Actual integer-u allocations/writes and Tree/nil phase effects close those clauses. Semantic node membership is a separate needed hierarchy-composition dependency; no runtime layer.',
        'frame_format':'Actual deletionFrameObject allocation constructs integer u and cursor memory; actual initial stack/new push allocations and append retain prior nonempty frame data. Non-u entry/pending/candidate/finish stores preserve before u witnesses. iter assignment ownership derives actual entered-tail iterator allocation. Actual primitive source histories transport metadata, not unchanged child/clock payloads.',
        'body_and_loop':'Every actual yielded/exhausted body composes current entry, pending, next and candidate/finish metadata. While resumes from derived current data. Initial hybrid call starts actual frame/stack allocation. Nonempty body/prefix preservation is meaningful; returned DeletionFrameNodeMemory [] is vacuous and does not decode semantic nodes or prove existence/termination.',
        'next':'Actual cursor obtained by frame iter read has role privateStorage21 from reachable cursor memory. BOTH native next yield/exhaustion and reverse-key scans retain actual index advance. Native readonly sorted constructors conflict with order=none. Actual foreign array store frames ALL Tree objects; no supplied after owner or unchanged heap premise.',
        'finish':'Actual conditional exit timestamp writes and ci-window increment frame Tree roles using before timestamp/window storage. Actual private22 stack pop and parent trigger/r/pending_child stores frame every owned Tree object. Current parent frame owner derives preceding clock/pop history and rest membership; no future certificate.',
        'pending_nil':'Every none/different/lastChild/locate branch retained. Actual private clear, ci array store, mutable selector cache/read/remove/ordered-add/LCA and trigger/r stores preserve sole-nil parent values. Parent contents may change. Actual pred reference and current storage derive after private clear; no unchanged hierarchy premise, selector correctness, or desired after parent map.',
        'next_finish_nil':'Actual observed cursor Tree frame and finish Tree frame derive parent nil preservation from ordinary BEFORE parent ownership/data.',
        'before_domain':'MaintainedBackendStorage; actual BEFORE frame/cursor/private metadata and roles; actual parent pred reference and sole-nil dictionary. Initial/frame/push allocation produces metadata, phase/loop induction transports it. Semantic ChildLayout membership, yielded graph/root-list/reverse label domains, child consistency/unique/current decoded parent maps and clock/Jungle relations remain separate ordinary domains to derive from legal constructor/complete-call histories.',
        'integer_format_is_semantic_node_membership':False,'terminal_empty_frame_memory_is_nonvacuous':False,
        'desired_after_owner_field_root_frame_decoder_hierarchy_nil_parent_map_oracle_certificate_assumed':False,
        'all_children_cleared_claimed':False,'selector_correctness_assumed':False,'parent_NoNilDictionary_claimed':False,
        'SourceOuterReads_previously_discharged':['childField','parentField','parentTyped','levelTyped','reverseTyped','rootRead'],
        'SourceOuterReads_new_partial_contributions':['bindings: reachable integer-u/cursor/private metadata and all body/prefix phases','nilOnlyRoot: actual pending/next/finish nil values in BEFORE domain'],
        'SourceOuterReads_residual':['full legal complete-history childCells','childValues','parentReads','consistent','unique','rootNil','intervalCells','intervalValues','reverseRead','nilOnlyRoot','bindings: semantic node and operand/environment domains'],
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,'whole_snapshot_binding_closed':False,'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'DELETION_FRAME_NODES_REVIEW.md reviews WHOLE D3/snapshot and all17 fields before any further dependency. All187 scopes retained; entire scope/proof/review required for promotion, statuses not permanently frozen. Both papers incomplete, Goal active/reducible first.',
        'next_scope':'Derive semantic integer-to-ChildLayout membership from actual source frame/iterator values and BEFORE graph/root-list/reverse label domains; derive candidate/ordered-selector AFTER child hierarchy/consistency, then compose deletion/accepted complete legal caller child/clock/Jungle domain. Snapshot binding next, then D1/D2/configuration/repair/caller correctness.',
        'supplementary_rerun':'Unmodified helper ran under same cgroup/256MiB cap; git archive malloc failed before any source check. Prior17/17 success and failed-bwrap JSON retained; failure log archived. No checker/helper/cap change.',
        'preserved_residual':'Broader initializers, fresh/nonvirtual/incoming/node/enumeration/env domains, implicit errors/existence/termination/driver continuation, old-row/detached-alias/bitwise/native-order/UF/physical/cost/cache/math/evidence/irreducible scopes; original selector/shortcut/repair/raw-bound refutations/corrections/retractions/checks/caps.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'DELETION_FRAME_NODES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'Deletion frame/phase binding differs')
    print('Immutable7f21 whole source templates and72 prior bindings passed;24 deletion-frame/phase roots matched;semantic node domains andwhole scopes partial')
if __name__=='__main__':main()
