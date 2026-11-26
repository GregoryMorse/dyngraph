"""Bind complete deletion binder/caller and actual constructor/full-call graph domain."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_deletion_dispatch_binding as preceding
from source_lnf_reject_binding import BIND_TEMPLATE
from source_rejection_control_binding import WHOLE_REM_TEMPLATE
from source_offline_crosscheck_binding import CROSSCHECK_TEMPLATE
from source_two_fresh_clock_binding import FROZEN as EARLIER_FROZEN
from source_lnf_commit_cleanup_binding import FROZEN as LNF_FROZEN
MODULES = ['SourceCallerDeletionMemory', 'SourceRedSeqDeletionBinder', 'SourceCallerDeletionCleanup', 'SourceCallerDeletionCrosscheck', 'SourceRedSeqDeletionCaller', 'SourceCallerDeletionRootKey', 'SourceCallerCompleteGraphHistory']


def products():
    previous = (FORMAL / 'LNF_DELETION_DISPATCH_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete logical deletion callback binding differs')
    frozen = {**EARLIER_FROZEN, **LNF_FROZEN}
    sources = {p: (REPO / p).read_bytes() for p in frozen}
    for path, raw in sources.items():
        require(hashlib.sha256(raw).hexdigest() == frozen[path], 'Frozen source differs: ' + path)
    functions = {n.name: n for n in ast.parse(sources['lnf/lnf_verify.py']).body if isinstance(n, ast.FunctionDef)}
    templates = {'bind_dec_dfs_reducible_lnf': BIND_TEMPLATE, '_red_seq_rem': WHOLE_REM_TEMPLATE, '_crosscheck_rejected_rem': CROSSCHECK_TEMPLATE}
    hashes = {}
    for name, template in templates.items():
        require(digest(functions[name]) == digest(ast.parse(template).body[0]), 'Complete caller differs: ' + name)
        hashes[name] = digest(functions[name])
    constants = ast.parse('BACK_EDGE, TREE_EDGE, FORWARD_EDGE, BACK_CROSS_EDGE, FORWARD_CROSS_EDGE = 0, 1, 2, 3, 4').body[0]
    require(any(digest(n) == digest(constants) for n in ast.parse(sources['dfs.py']).body), 'Classifier constants differ')
    roots = []
    for module in MODULES:
        text = (FORMAL / 'LNF/Reducible' / (module + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + n for n in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', text, re.M)]
    require(len(roots) == len(set(roots)) == 29, 'Complete deletion caller root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'preceding_binding_count': 67,
        'checked_previous_complete_deletion_callback_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'frozen_sources': frozen, 'whole_caller_templates': templates, 'whole_caller_ast_sha256': hashes,
        'actual_classifier_constants_ast_sha256': digest(constants),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Whole accepted/rejected deletion callback must join actual binder/root-parameter cleanup and both graph methods to derive current complete-call metadata/domain. Source operations and existing logical heap primitives suffice; no runtime layer.',
        'actual_binder': 'Literal classifier output binds FORWARD_EDGE2 and moved optional subtree reference. Actual prepare/snapshot, d/l tuple operand reads, complete DFS probe and SAME whole LNF callback retained. Normal completion returns produced heap; explicit irreducible error performs own optional saved restore and rethrows. Rejection implies moved/snapshot actually present. No unchanged AFTER or chosen normal callback state.',
        'actual_cleanup': 'General root parameter retained, current short-circuit root/key/pred-length/succ-length guard and ordered endpoint loop. Identical actual paired dictionary deletion, DFS node removal and LNF tuple cleanup body reused. Current true guard derives both empty rows; old reciprocity excludes every remaining link and graph-domain preservation follows actual changes. Root references derive from non-root guard/other-key effects.',
        'actual_crosscheck': 'Enabled mutable deletion replay capture/remove/full DFS/offline oracle/restore/reinsert and verdict/diagnostic compose. Ordinary graph domain follows actual native methods and produced private/graph frames; no desired oracle verdict or whole graph equality assumption.',
        'whole_caller': 'All modeled normal/explicit outcomes: returnedTrue actual cleanup, returnedFalse own restore/paired reinsertion/enabled crosscheck, falsePositive diagnostic without cleanup. New classifier/moved coupling specializes previous SAME-run original DFS/graph/LNF rejection data. BOTH root references retained.',
        'constructor_history': 'Actual singleton root1 construction plus finite sequences of ONLY complete insertion/deletion calls derive current joint caller memory, paired keys/unique reference rows/canonical integer sets/closed members/reciprocity and BOTH original root1 graph references. No arbitrary primitive history or current/AFTER graph relation/domain/owner/frame/key/validity certificate.',
        'exact_normal_domain': 'Whole deletion source-call constructors retain ordinary BEFORE DFS payload reads and accepted-route succ field. Existing full DFS literal runs carry their normal representation inputs. These source-domain premises are BEFORE data, not desired outputs; deriving all semantic normal inputs from legal reachable complete histories remains open. Finite modeled calls do not prove run existence/termination, every implicit exception, Python interpreter refinement or actual driver exception continuation.',
        'root_scope': 'Deletion binder/caller/cleanup/root-reference results retain arbitrary root parameter. Combined constructor/insertion-deletion history uses root1 because existing exact _red_seq_add specialization and audited driver use1. No universal arbitrary-root insertion history is inferred.',
        'whole_deletion_binder_outer_cleanup_all_modeled_outcomes_memory_graph_domain_derived': True,
        'actual_constructor_complete_insertion_deletion_calls_derive_graph_domain_and_original_root1_refs': True,
        'actual_classifier_forward_moved_bindings_and_root_parameter_retained': True,
        'after_state_frame_memory_owner_domain_body_header_or_oracle_certificate_assumed': False,
        'unrestricted_primitive_history_used': False,
        'universal_legal_history_normal_BEFORE_Jungle_clock_DFS_LNF_domain_closed': False,
        'run_existence_termination_all_implicit_errors_or_driver_exception_continuation_proved': False,
        'probe_apply_idempotence_assumed': False,
        'mathematical_LNF_cache_selector_shortcut_acceptance_correctness_proved': False,
        'full_native_physical_interpreter_source_cost_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'DELETION_CALLER_REVIEW.md reviews WHOLE D3/snapshot/domain before another dependency. Entire statuses/reviews may advance only whole scope/proof/review; both papers incomplete and Goal active/reducible first.',
        'next_scope': 'Derive actual Tree succ-reference, virtual root/default flags/optional-field absence along constructor/complete calls; audit exact normal SourceOuterReads/Jungle/clock/DFS/LNF/fresh/incoming-nonisolation inputs, then whole D3/snapshot closure if entire requirements pass. D1/D2/configuration/repair/caller correctness next.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DELETION_CALLER_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Complete deletion caller binding differs')
    print('Frozen complete binder/removal/crosscheck ASTs and67 prior bindings passed;29 roots matched;actual complete insertion/deletion graph-domain history closed, whole scopes partial')


if __name__ == '__main__':
    main()
