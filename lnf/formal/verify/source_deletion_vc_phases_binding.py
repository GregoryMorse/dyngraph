"""Bind complete actual deletion vc subset through all local phases and loops."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require
import source_deletion_vc_binding as preceding
MODULES=['SourceDeletionSetFrames', 'SourceDeletionTreeSetFrames', 'SourceDeletionPhaseVcSubset', 'SourceDeletionLoopVcSubset']

def products():
    previous=(FORMAL/'DELETION_VC_SOURCE_BINDING.json').read_bytes()
    require(previous==preceding.products(),'Previous vc/predecessor binding differs')
    frozen=json.loads(previous)['frozen_sources']
    for path,sha in frozen.items(): require(hashlib.sha256((REPO/path).read_bytes()).hexdigest()==sha,'Frozen source differs: '+path)
    roots=[]
    for module in MODULES:
        source=(FORMAL/'LNF/Reducible'/(module+'.lean')).read_text()
        roots+=['LNF.Reducible.DfsD3.'+name for name in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)',source,re.M)]
    require(len(roots)==len(set(roots))==38,'Complete deletion vc-phase root count differs')
    return (json.dumps({
        'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_claim_id':'red:inline:snapshot_binding',
        'preceding_binding_count':77,'checked_previous_vc_binding_sha256':hashlib.sha256(previous).hexdigest(),
        'frozen_sources':frozen,'independent_template_commit':'7f21f75317f1c378065c8077dcc6d48a9f5d0077',
        'lean_module_sha256':{name:hashlib.sha256((FORMAL/'LNF/Reducible'/(name+'.lean')).read_bytes()).hexdigest() for name in MODULES},'proof_roots':roots,
        'finite_necessary_dependency':'Source-generated real vc must survive SAME interleaved deletion phases before later selector calls. Derive exact subset through all actual entry/pending/cursor/candidate/finish/body/while/hybrid/outer operations. No added runtime layer.',
        'nonset_frames':'Actual allocate preserves old objects; array/dictionary/attributes mutations cannot alias a typed set. Default Tree remove/add/BOTH ordered methods, clear, raw selector cache/remove/ordered-add/readonly LCA, timestamps/exit, cursor creation/advance, push/start/pop and pending/control writes preserve every existing set by actual effects.',
        'entry':'Actual visited insertion preserves vc under vc!=visited derived from BEFORE private24/private3 roles. Actual vc native remove transports membership subset; no arbitrary generic MaintainedBackendHistory.set premise used.',
        'complete_phases':'All local branches, body yield/exhausted, inner while empty/resume/return, hybrid start, outer while done/step derive vc subset. Real encoded BEFORE vc and actual subset produce decoded AFTER real vc and label-membership subset with actual enumeration retained. Actual subtree-generated vc supplies hybrid with current roles derived from source history.',
        'before_domain':'Ordinary real encoded vc, distinct vc/visited (actual BEFORE roles derive this), actual finite source runs. Subtree-to-hybrid adds BEFORE maintained storage, GraphHierarchy, nonvirtual target, visited role. Complete initial legal-history semantic node/graph/hierarchy/clock domain specialization remains.',
        'desired_after_owner_field_root_frame_decoder_hierarchy_nil_parent_map_oracle_certificate_assumed':False,
        'knownSelected_or_future_label_certificate_assumed':False,
        'generic_arbitrary_set_history_used_to_preserve_vc':False,
        'selector_correctness_or_score_region_optimality_assumed':False,
        'Jungle_acyclicity_correctness_inferred_from_consistency':False,
        'empty_after_state_or_termination_or_native_enumeration_order_claimed':False,
        'SourceOuterReads_previously_discharged':['childField', 'parentField', 'parentTyped', 'levelTyped', 'reverseTyped', 'rootRead'],
        'SourceOuterReads_new_partial_contributions':['bindings: source-generated real vc now preserves through complete finite deletion phases/loops without AFTER certificates', 'child/parent/root fields: actual Tree/selector/control effect decomposition retained; full semantic hierarchy/Jungle composition remains'],
        'SourceOuterReads_residual':['legal constructor/update/restore/current semantic predecessor and initial hierarchy specialization', 'root-list/reverse/current cursor/control/LCA r/nextRoot encoded coverage through interleaved phases', 'full entry/pending/next/candidate/finish/body/while/deletion/accepted caller child/parent/Jungle correspondence', 'intervalCells/intervalValues/reverseRead exact clock semantics', 'nilOnlyRoot complete legal histories and concrete caller bindings'],
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed':False,
        'whole_D3_closed':False,
        'whole_snapshot_binding_closed':False,
        'full_native_physical_interpreter_source_cost_refinement_complete':False,
        'review':'DELETION_VC_PHASES_REVIEW.md reviews whole D3/snapshot and all17 fields before further dependency. All187 scopes retained; advance only whole scope proved/reviewed. Both papers incomplete; Goal active/reducible first.',
        'next_scope':'Derive interleaved root-list/reverse/current native/reverse cursor/control labels including LCA returned nextRoot/r; compose complete semantic child/parent/clock/Jungle and legal caller domains. vc source generation/full finite subset, predecessor transport and raw selector/locate/pending proofs reused. Whole D3 review before further layer; snapshot next, D1/D2/configuration/repair/caller after.',
        'preserved_residual':'Original selector/shortcut/repair/raw-bound refutations/corrections/retractions/proofs/checks/caps, wider initialization/nonvirtual/fresh/incoming/env/enumeration/implicit-error/existence/termination/driver domains, old-row/detached-alias/bitwise/native-order/UF/physical/cost/cache/math/evidence/irreducible scopes, supplementary prior successes/failures.'
    },indent=2)+'\n').encode()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();data=products();path=FORMAL/'DELETION_VC_PHASES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:require(path.read_bytes()==data,'Complete deletion vc-phase binding differs')
    print('Immutable7f21 whole source templates and77 prior bindings passed;38 deletion-vc-phase roots matched;whole scopes andlegal-history domains partial')
if __name__=='__main__':main()
