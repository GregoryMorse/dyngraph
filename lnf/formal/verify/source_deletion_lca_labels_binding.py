"""Bind actual LCA returned labels and complete pending semantic controls."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_deletion_vc_phases_binding as preceding
MODULES=['SourceDeletionLcaLabels', 'SourceDeletionSelectorControlLabels', 'SourceDeletionFrameControlReads', 'SourceDeletionPendingControlLabels']

def products():
    previous=(FORMAL/'DELETION_VC_PHASES_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous complete vc-phase binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        source=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots+=['LNF.Reducible.DfsD3.'+name for name in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',source,re.M)]
    require(len(roots)==len(set(roots))==15,'Actual LCA/pending control root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':78,'checked_previous_vc_phases_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{name:hashlib.sha256((FORMAL/'LNF/Reducible'/(name+'.lean')).read_bytes()).hexdigest() for name in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'Remaining raw locator/pending r control needs actual returned LCA semantic label. Derive from current parent/root reads, actual normal collect/seek, produced ordered hierarchy and encoded previousRoot-or-source input; derive controls from literal startup/push/write/read. No runtime layer.',
        'lca':'Actual heap collection yields encoded semantic path. Seek at None cannot normally finish actual membership/root/subscript branches. Current parent/root reads therefore derive result N and abstract SAME parent walk without nil-only-root or returned-label certificate. Exact LCA/Jungle correctness and execution existence/termination remain.',
        'raw_locator':'Literal cache/selector/current parent/root read/remove/BOTH ordered-add produces current hierarchy. Actual LCA source uses encoded optional previousRoot.getD source; selected parent is source-decoded. Derive nextRoot N and selected trigger N, not assume labels or oracle.',
        'controls':'Actual six-field startup/push constructs optional encoded trigger/r. Same-frame writes/object frames derive current read predicates and optional decode. Complete pending none/different/lastChild/locate retains actual clear/window/selector/LCA/trigger/r stores; current r decode supplies actual LCA input and raw selector output labels supply both stores.',
        'before_domain':'BEFORE maintained storage/current GraphHierarchy/rootRead/encoded real vc/predecessor GraphInputReads/private frame role/optional semantic trigger-r and source N. Current states derive through actual clear/cache/ordered operations. Remaining legal constructor/update/restore/full-phase receiver/control/hierarchy/clock/Jungle domains explicit.',
        'desired_after_owner_field_root_frame_decoder_hierarchy_nil_parent_map_oracle_certificate_assumed':False,
        'knownSelected_knownLca_or_future_label_certificate_assumed':False,
        'nil_only_root_certificate_required_for_lca_label_provenance':False,
        'selector_correctness_or_score_region_optimality_assumed':False,
        'Jungle_acyclicity_or_exact_LCA_correctness_inferred_from_consistency':False,
        'execution_existence_termination_or_native_enumeration_order_claimed':False,
        'SourceOuterReads_previously_discharged':['childField', 'parentField', 'parentTyped', 'levelTyped', 'reverseTyped', 'rootRead'],
        'SourceOuterReads_new_partial_contributions':['bindings: actual locator nextRoot and complete pending trigger/r labels from source parent/root/vc/predecessor/control data', 'parentReads/rootRead: SAME produced hierarchy used to decode actual LCA walk, no desired AFTER hierarchy'],
        'SourceOuterReads_residual':['legal constructor/update/restore/current semantic predecessor and initial hierarchy specialization', 'root-list/reverse/current cursor and remaining entry/candidate/finish/body/while optional control coverage', 'full child/parent/Jungle/clock and accepted legal caller correspondence', 'intervalCells/intervalValues/reverseRead exact semantics', 'nilOnlyRoot complete legal histories and concrete caller bindings'],
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,
        'whole_snapshot_binding_closed':False,
        'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'DELETION_LCA_LABELS_REVIEW.md reviews whole D3/snapshot and all17 fields before further dependency. All187 scopes retained; promote only entire scope proved/reviewed. Both papers incomplete; Goal active/reducible first.',
        'next_scope':'Derive root-list/reverse/current native-reverse cursor coverage and optional controls through remaining actual entry/candidate/finish/body/while; compose full semantic child/parent/clock/Jungle and legal caller domain. Reuse closed locator nextRoot and pending trigger/r labels, real vc/full finite subset/predecessor/raw-selector/ordered/iterator/frame roots. Whole D3 review before layers; snapshot next, D1/D2/configuration/repair/caller after.',
        'preserved_residual':'Original selector/shortcut/repair/raw-bound refutations/corrections/retractions/proofs/checks/caps, wider initialization/nonvirtual/fresh/incoming/env/enumeration/implicit-error/existence/termination/driver domains, old-row/detached-alias/bitwise/native-order/UF/physical/cost/cache/math/evidence/irreducible scopes, supplementary prior successes/failures.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'DELETION_LCA_LABELS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'Actual LCA/pending control binding differs')
    print('Immutable7f21 whole source templates and78 prior bindings passed;15 LCA-pending-control roots matched;whole scopes andlegal-history domains partial')
if __name__=='__main__':main()
