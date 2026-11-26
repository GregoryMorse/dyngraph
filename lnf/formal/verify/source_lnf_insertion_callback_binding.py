"""Bind whole actual insertion callback control, fields and current metadata."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, require, digest
import source_lnf_commit_cleanup_binding as preceding
MODULES = ['SourceLnfInsertionControl', 'SourceLnfInsertionPrivate', 'SourceLnfInsertionCallback', 'SourceJointCallerInsertionHistory']
WHOLE_TEMPLATE = '''
def do_inc_reducible_tarjan_lnf(x, y, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes, irreducible_is_error=True):
    overlay = _make_overlay(pred, dfs_tree, dfs_int, loopheaders)
    newloopheads, committed, eff, find_loop_head, collapse = overlay
    demotes = []
    def reject():
        if not irreducible_is_error:
            return False
        raise ValueError("Irreducible")
    def accept():
        if not irreducible_is_error:
            return True
        _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)
    if x == y:
        if not irreducible_is_error:
            return True
        if looptypes[x] == NONHEADER:
            looptypes[x] = SELF
            loopcounts[0] += 1
        return
    if (dfs.do_isForwardEdge(dfs_tree, dfs_int, x, y) or dfs.do_isCrossEdge(dfs_int, x, y)) and loopheaders[y] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[y], x):
        return reject()
    if dfs.do_isForwardEdge(dfs_tree, dfs_int, x, y) or dfs.do_isCrossEdge(dfs_int, x, y) and loopheaders[y] == 0:
        return accept()
    if dfs.do_isBackEdge(dfs_tree, dfs_int, x, y):
        h = find_loop_head(x, y)
        if y == loopheaders[h]:
            return accept()
        if collapse(y, {h}) is None:
            return reject()
        return accept()
    if dfs_tree.pred[y] != x and loopheaders[y] != 0:
        h = find_loop_head(x, loopheaders[y])
        if loopheaders[y] == loopheaders[h]:
            return accept()
        if collapse(loopheaders[y], {h}) is None:
            return reject()
        return accept()
    if dfs_tree.pred[y] == x:
        demotes = _rehang_repair(dfs_tree.subTree(y), overlay, pred, dfs_tree, dfs_int, loopheaders, looptypes)
        if demotes is None:
            return reject()
        hy = eff(y)
        if hy != 0:
            h = find_loop_head(x, hy)
            if h != hy and eff(h) != hy:
                if collapse(hy, {h}) is None:
                    return reject()
        return accept()
    return accept()
'''
HELPERS = {
    'do_isForwardEdge': 'def do_isForwardEdge(dfs_tree, dfs_int, x, y): return dfs_tree.pred[y] != x and do_isAncestor(dfs_int, x, y)',
    'do_isCrossEdge': 'def do_isCrossEdge(dfs_int, x, y): return do_isBackCrossEdge(dfs_int, x, y) or do_isForwardCrossEdge(dfs_int, x, y)'
}


def products():
    previous = (FORMAL / 'LNF_COMMIT_CLEANUP_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous whole commit/cleanup binding differs')
    red = (REPO / 'lnf/lnf_red.py').read_bytes()
    dfs = (REPO / 'dfs.py').read_bytes()
    require(hashlib.sha256(red).hexdigest() == preceding.FROZEN['lnf/lnf_red.py'], 'Frozen insertion source bytes differ')
    require(hashlib.sha256(dfs).hexdigest() == '46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c', 'Frozen DFS source bytes differ')
    red_fns = {n.name: n for n in ast.parse(red).body if isinstance(n, ast.FunctionDef)}
    dfs_fns = {n.name: n for n in ast.parse(dfs).body if isinstance(n, ast.FunctionDef)}
    require(digest(red_fns['do_inc_reducible_tarjan_lnf']) == digest(ast.parse(WHOLE_TEMPLATE).body[0]), 'Whole insertion callback differs')
    for name, template in HELPERS.items():
        require(digest(dfs_fns[name]) == digest(ast.parse(template).body[0]), 'Actual readonly forward/cross helper differs: ' + name)
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 42, 'Whole insertion callback root count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'checked_previous_commit_cleanup_binding_sha256': hashlib.sha256(previous).hexdigest(), 'preceding_binding_count': 49,
        'frozen_sources': {'lnf/lnf_red.py': hashlib.sha256(red).hexdigest(), 'dfs.py': hashlib.sha256(dfs).hexdigest()},
        'whole_insertion_template': WHOLE_TEMPLATE, 'whole_insertion_ast_sha256': digest(red_fns['do_inc_reducible_tarjan_lnf']),
        'whole_readonly_helpers': HELPERS, 'helper_ast_sha256': {n: digest(dfs_fns[n]) for n in HELPERS},
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots,
        'finite_necessary_dependency': 'Whole insertion callback current metadata and probe/reject fields must follow every actual branch and mode, not a guessed accepted callback or an assumption equating probe/apply. This finite control/storage source job adds no runtime layer.',
        'guards_and_lexical_order': 'Actual make/unpack/empty demotes precede local inert funnel definitions and self test. Source forward/cross/back helpers and guards retain and/or precedence, short circuit, current parent/interval reads, repeated loopheaders[y] reads and explicit parent fallthrough. Existing logical closure tokens are read from actual overlay tuple. LF header capture and count/type parameters bind constructor/current tuple operands; tags are existing logical allocation annotations, not physical tags or after metadata.',
        'whole_branches': 'All self, first geometric reject, forward/cross trivial, back/find/compare/singleton collapse, cross-loop target read/find/repeated compare/repeated collapse-head argument, tree/subTree/whole rehang/demotes replacement/overlay eff(y)/nonzero find/short-circuit h versus hy/eff(h)/singleton enclosing collapse and final accept branches are retained. Actual singleton set allocates before SAME collapse. Subtree visit/pop/add/extend effects and original-object/owner/live/overlay transport are derived; no computed moved/header/body/correct output certificate.',
        'finish_modes': 'Self probe returns True BEFORE type read; self apply reads current type then optionally writes SELF3/count0+1. Accept probe returns True before any commit; accept apply calls SAME whole actual _commit_overlay and returns implicit None. Reject probe returns False; apply reject raises logical ValueError before any LF commit. Return None, True/False and explicit error are distinct. Physical exception allocation/interpreter/implicit failures remain qualified.',
        'proved_fields': 'Actual private prefix and every search/helper path derive all callback-entry object frames and current LF/core/BOTH graph metadata from source operations. Whole probe or explicit error preserves EVERY original object and all five LF field objects/owners exactly. Apply permits count/header/type contents to change while deriving current metadata and EVERY OTHER before-owned object/owner frame, including DFS/graph/snapshot/entries/d-l-outer tuple fields. This is not whole-heap equality: fresh private objects may exist.',
        'caller_history': 'Constructor plus supported updates supplies current domain and all tuple operands for a whole insertion callback without a supplied current ownership interface. Repeated whole callbacks/other supported update chunks derive current joint metadata. Each probe and apply is its OWN execution; no verdict/effect equality or idempotence assumption relates two runs. Full surrounding DFS/graph/new-node/crosscheck/cleanup caller projection remains open.',
        'domain': 'Finite successful normal logical plain Int labels/interval/header/type/count values, ordinary Tree attributes/containers and Bool probe/apply modes. Existing tuple/unpack/argument/lexical/list/set/sort/native/explicit-error erasures retained. Metadata lemmas may hold in broader logical shape domains; Python correspondence is NOT claimed for arbitrary malformed LF values, bool/int collisions, unowned aliases, custom key/descriptor/subclass/concurrent/implicit-failure domains. Source AST/manual binding is not a physical interpreter/termination/existence proof. Any-permutation sort erasure remains qualified.',
        'whole_normal_logical_insertion_callback_control_metadata_proved': True,
        'whole_probe_and_explicit_rejection_every_original_object_and_LNF_fields_proved': True,
        'constructor_supported_history_and_repeated_whole_callbacks_current_metadata_proved': True,
        'probe_apply_idempotence_assumed': False,
        'mathematical_acceptance_oracle_correctness_proved': False,
        'complete_DFS_graph_new_node_crosscheck_cleanup_caller_binding_proved': False,
        'full_native_physical_interpreter_sort_exception_source_refinement_complete': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'LNF_INSERTION_CALLBACK_REVIEW.md reviews exact whole D3/snapshot statement/domain before another dependency. Whole status/review partial, papers incomplete, Goal active/reducible first; statuses advance only entire proof/review and are not permanently frozen.',
        'next_scope': 'Full actual _red_seq_add graph/DFS/probe/reject restore/enabled insertion crosscheck/withdraw/new-node cleanup and apply caller chronology; deletion accepted dispatch after repair commit prefix. Derive current joint domain through whole DFS/caller runs and exact original-data rollback, without idempotence/accepted correctness/after certificate. Preserve all other caller/bitwise alias/set-order/UF fallback/native/physical/implicit failure/existence/termination/math acceptance/correctness/D1/D2/configuration/repair/cost/refutation/correction/checker/resource gaps.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'LNF_INSERTION_CALLBACK_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Whole insertion callback control/domain binding differs')
    print('Frozen whole insertion callback/forward/cross helpers and49 prior bindings passed;42 roots matched;whole caller/native/math scopes remain partial')


if __name__ == '__main__':
    main()
