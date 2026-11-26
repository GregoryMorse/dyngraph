"""Review the literal complete DFS restore/storage bridge required by D3.

This binds normal native-container source semantics. Snapshot correspondence,
caller rejection correctness and full maintained-history embedding stay open.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
import source_dfs_data_binding as preceding

MODULES = ['SourceDfsDictionaryUpdate', 'SourceDfsRestoreComprehension', 'SourceDfsRestoreCopiedDictionary',
           'SourceDfsRestoreRemaining', 'SourceDfsRestoreRun', 'SourceDfsRestoreOuter']
CALLERS = preceding.CALLERS
RESTORE_TEMPLATE = '''def restore_dfs(snap, dfs_tree, dfs_int, dfs_revint):
  tsucc, tpred, root_succ, level, ints, revints = snap
  dfs_tree.succ.clear(); dfs_tree.succ.update({x: list(y) for x, y in tsucc.items()})
  dfs_tree.pred.clear(); dfs_tree.pred.update(tpred)
  dfs_tree.root_succ[:] = root_succ
  if level is not None: dfs_tree.level.clear(); dfs_tree.level.update(level)
  dfs_int.clear(); dfs_int.update({x: list(y) for x, y in ints.items()})
  dfs_revint.clear(); dfs_revint.update(revints)
'''


def products():
    previous = (FORMAL / 'DFS_DATA_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous constructor data/whole-D3 review binding differs')
    template = ast.parse(RESTORE_TEMPLATE).body[0]
    body_hash = digest(ast.Module(body=template.body, type_ignores=[]))
    caller_asts = {}
    for path, expected in CALLERS.items():
        data = (REPO / path).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, 'Frozen caller changed: ' + path)
        module = ast.parse(data)
        prefix = '' if path == 'lnf/lnf_verify.py' else '_'
        restore = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == prefix + 'restore_dfs')
        require(digest(ast.Module(body=restore.body, type_ignores=[])) == body_hash, 'Literal restore body/template differs')
        require([a.arg for a in restore.args.args] == ['snap', 'dfs_tree', 'dfs_int', 'dfs_revint'], 'Restore argument bindings differ')
        names = [n.id for n in restore.body[0].targets[0].elts]
        require(names == ['tsucc', 'tpred', 'root_succ', 'level', 'ints', 'revints'], 'Actual six-field unpack differs')
        anchors = [('tuple_unpack', restore.body[0]), ('child_clear', restore.body[1]), ('complete_child_comprehension_then_update', restore.body[2]),
                   ('parent_clear', restore.body[3]), ('parent_update', restore.body[4]), ('root_slice', restore.body[5]),
                   ('optional_level_identity_guard_clear_update', restore.body[6]), ('interval_clear', restore.body[7]),
                   ('complete_interval_comprehension_then_update', restore.body[8]), ('reverse_clear', restore.body[9]), ('reverse_update', restore.body[10])]
        caller_asts[path] = {'function_ast_sha256': digest(restore), 'body_ast_sha256': body_hash,
                             'anchors': {name: {'lines': [n.lineno, n.end_lineno], 'ast_sha256': digest(n)} for name, n in anchors}}
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots.extend('LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+(\w+)', source, re.M))
    require(len(roots) == len(set(roots)), 'Duplicate new declaration')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'source_sha256': FROZEN,
        'caller_source_sha256': CALLERS, 'checked_previous_data_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'literal_restore_template': RESTORE_TEMPLATE, 'literal_restore_body_ast_sha256': body_hash, 'caller_ast_review': caller_asts,
        'lean_module_sha256': {name: hashlib.sha256((FORMAL / 'LNF/Reducible' / (name + '.lean')).read_bytes()).hexdigest() for name in MODULES},
        'proof_roots': roots,
        'dictionary_update': 'dictionaryUpdate reads BOTH actual target/source dictionary objects on the SAME heap. Source values overwrite, with genuinely new keys appended in actual source order; dictionaryUpdate_empty derives exact empty-target replacement contents/order. This is ordinary logical plain native integer-key dictionary semantics with the actual finite unique dictionary key order, not a compiler/ABI/callback or physical cost theorem. Malformed map/order objects outside the ordinary native representation are not used to claim whole source coverage.',
        'actual_comprehension': 'SourceListComprehensionRun reads source.items dictionary/key order, creates a fresh empty temporary dictionary and executes DictionaryListCopyLoop through EVERY captured key until []. Each actual item read supplies an existing array reference; each actual list read supplies copied values; allocation and temporary-pointer stores construct ArrayCellRegistry. No target backend dictionary is populated during this comprehension. Source dictionary equality/order is derived through the entire comprehension from fresh temporary separation and actual operations. No desirable copied contents or after registry is supplied.',
        'role_annotation': 'restoreTemporaryRole is an erased logical role privateStorage7, not a physical object tag, new allocator or runtime layer. It is assigned by successful fresh temporary allocation; each child/interval copied list role is assigned by its fresh source allocation. All current tags/live/frames follow along the SAME heap. Current temporary typing/role used by the proof is the output of preceding allocation/loop, not an after-certificate input.',
        'copied_target_restore': 'SourceCopiedDictionaryRestoreRun preserves exact clear -> WHOLE temporary comprehension -> bulk update order. sourceCopiedChildRestore_projection and sourceCopiedIntervalRestore_projection derive JointBackendStorage using the PROVED temporary registry. Target lookup roles/type derive from actual source overlays and original target cells; dictionary update frames list payloads by actual dictionary/array type exclusion. This closes the earlier immediate-target-copy versus actual whole-comprehension timing mismatch.',
        'remaining_fields': 'SourceShallowDictionaryRestoreRun has actual clear then source dictionary update for pred/level/reverse. Parent/level receiver ownership is derived from actual current Tree field reads and constructed TreeFieldRegistry; reverse ownership from the constructed clock. arraySliceAssign reads actual target/source arrays and replaces target payload in place. SourceOptionalLevelRestoreRun retains actual source identity None branch or reference branch with actual Tree.level read and shallow restore.',
        'complete_literal_run': 'DfsRestoreInputs names the six ordinary unpacked snapshot references/optional value, in the AST-checked exact order; it is NOT a correct snapshot-data certificate. SourceDfsRestoreRun sequences child field/restore, parent field/restore, root field/slice, optional level, interval restore and reverse restore on SAME produced heaps. sourceDfsRestore_projection derives all joint storage clauses for both depth choices; attributeFrame derives unchanged entire Tree attribute object/order/pointers/flags/absence; dictionaryType derives every pre-existing dictionary stays a dictionary. Mutable restored contents may change.',
        'constructor_restore_outer_bridge': 'sourceHistoryRestore_projection/attributes/read/dictionaryTypes compose actual constructor+supported history then THAT full restore, not a chosen correct restore output. sourceHistoryRestore_defaultOuterMemory DERIVES complete SourceOuterMemory before the NEXT backend call from ordinary current child/parent/clock/environment reads and Jungle properties. No current source interface/owner/live/root/pointer/type or desired old snapshot/after configuration is an input. Current reads refer to the state before that NEXT call; equality with pre-probe data is not assumed or claimed.',
        'whole_D3_review': 'DFS_RESTORE_REVIEW.md assesses exact D3 guards, non-adoption, every field/alias, full constructor/restore bridge scope and remaining whole domain. Constructor data and complete literal restore storage provenance are now derived in the documented domain. Whole D3 remains partial pending the remaining actual initializer/maintained history domain acceptance; all statuses may advance when ENTIRE scopes pass.',
        'residual_scope': 'NEXT ONLY exact whole-D3 acceptance and its necessary remaining initializer/reachable history clauses: init_dfs nonempty clock RHS (not the empty do_dfs seed), any required optional initializer/source node/key deletions and graph payload/domain updates, actual backend-history annotation embedding, enabled level NoNil through actual integer/restore data. Current joint history keeps graph payload readonly; full maintained histories are not asserted. Ordinary valid BEFORE Jungle/payload conditions are not full D1 correctness. Full snapshot content/copy correspondence, alias/identity/restored equality on EVERY rejection, graph changes/new-node rollback and caller correctness remain snapshot_binding next; no probe/apply idempotence premise. No physical CPython allocator/ABI/GC/GIL/compiler expansion, checker/resource change, removed proof/counterexample/correction/retraction or softened cost/exception/termination scope. Both papers incomplete; Goal active, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_RESTORE_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Literal restore/constructor bridge/whole-D3 domain scope differs')
    print('All three frozen restore bodies match literal template; nineteen prior bindings and complete restore storage bridge passed')


if __name__ == '__main__':
    main()
