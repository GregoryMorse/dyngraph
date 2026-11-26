"""Bind actual paired graph edits/node fragments and honest full caller gaps."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from source_dfs_d3_binding import FORMAL, REPO, FROZEN, require, digest
from source_dfs_restore_binding import CALLERS
import source_dfs_deletion_payload_binding as preceding

MODULES = ['SourceDfsSnapshotGraphPayload', 'SourceDfsCallerGraphStorage',
           'SourceDfsCallerEdgeData', 'SourceDfsSnapshotNodeCleanup', 'SourceDfsCallerGraphNodes']


def statements(text):
    return ast.parse(text).body


def fragments(scope, text):
    template = statements(text)
    expected = digest(ast.Module(body=template, type_ignores=[]))
    found = []
    for node in ast.walk(scope):
        for _, value in ast.iter_fields(node):
            if not isinstance(value, list) or not value or not all(isinstance(v, ast.stmt) for v in value):
                continue
            for index in range(len(value) - len(template) + 1):
                chunk = value[index:index + len(template)]
                if digest(ast.Module(body=chunk, type_ignores=[])) == expected:
                    found.append({'lines': [chunk[0].lineno, chunk[-1].end_lineno], 'ast_sha256': expected})
    require(found, 'Actual consecutive source fragment missing: ' + text)
    return {'literal_template': text, 'occurrences': found}


def products():
    previous = (FORMAL / 'DFS_DELETION_PAYLOAD_SOURCE_BINDING.json').read_bytes()
    require(previous == preceding.products(), 'Previous complete deletion payload/source/domain binding differs')
    parsed = {}
    for path, expected in dict(FROZEN, **CALLERS).items():
        source = (REPO / path).read_bytes()
        require(hashlib.sha256(source).hexdigest() == expected, 'Frozen source differs: ' + path)
        parsed[path] = ast.parse(source, filename=path)
    verify = {n.name: n for n in parsed['lnf/lnf_verify.py'].body if isinstance(n, ast.FunctionDef)}
    graph = {n.name: n for n in parsed['graph.py'].body if isinstance(n, ast.FunctionDef)}
    uf_class = next(n for n in parsed['lnf/lnf_inc_unionfind.py'].body if isinstance(n, ast.ClassDef) and n.name == 'UFHybridLNF')
    uf = {n.name: n for n in uf_class.body if isinstance(n, ast.FunctionDef)}
    selected = {
        'verify._red_seq_add': (verify['_red_seq_add'], [
            'succ[n] = set()\npred[n] = set()', 'succ[a].add(b)\npred[b].add(a)',
            'succ[a].remove(b)\npred[b].remove(a)', 'del succ[n]\ndel pred[n]']),
        'verify._red_seq_rem': (verify['_red_seq_rem'], [
            'succ[a].remove(b)\npred[b].remove(a)', 'succ[a].add(b)\npred[b].add(a)',
            'del succ[n]\ndel pred[n]']),
        'graph.timing_test': (graph['timing_test'], [
            'succ[a].add(b)\npred[b].add(a)', 'succ[a].remove(b)\npred[b].remove(a)',
            'succ[a] = set()\npred[a] = set()', 'succ[b] = set()\npred[b] = set()',
            'del succ[a]\ndel pred[a]', 'del succ[b]\ndel pred[b]']),
        'UFHybridLNF.insert_edge': (uf['insert_edge'], [
            'self.succ[x].add(y)\nself.pred[y].add(x)',
            'self.succ[x].discard(y)\nself.pred[y].discard(x)']),
        'UFHybridLNF.add_node': (uf['add_node'], ['self.succ[n] = set()\nself.pred[n] = set()']),
        'UFHybridLNF.remove_node': (uf['remove_node'], ['del self.succ[n]\ndel self.pred[n]'])
    }
    anchors = {name: {'whole_function_ast_sha256': digest(scope),
                      'lines': [scope.lineno, scope.end_lineno],
                      'fragments': [fragments(scope, text) for text in templates]}
               for name, (scope, templates) in selected.items()}
    guards = {}
    for name, root in [('_red_seq_add', '1'), ('_red_seq_rem', 'root')]:
        text = 'n != ' + root + ' and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0'
        expected = digest(ast.parse(text, mode='eval').body)
        found = [n for n in ast.walk(verify[name]) if isinstance(n, ast.If) and digest(n.test) == expected]
        require(len(found) == 1, 'Actual root/presence/incoming/outgoing short-circuit cleanup guard differs')
        guards[name] = {'literal_expression': text, 'ast_sha256': expected,
                        'lines': [found[0].lineno, found[0].end_lineno]}
    roots = []
    for name in MODULES:
        source = (FORMAL / 'LNF/Reducible' / (name + '.lean')).read_text()
        roots += ['LNF.Reducible.DfsD3.' + root for root in re.findall(
            r'^(?:noncomputable\s+)?(?:structure|def|inductive|theorem)\s+([\w.]+)', source, re.M)]
    require(len(roots) == len(set(roots)) == 56, 'Paired caller graph/node payload declaration count differs')
    return (json.dumps({
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding', 'dependency_for': 'red:inline:dfs_d3',
        'source_sha256': FROZEN, 'caller_source_sha256': CALLERS,
        'checked_previous_deletion_payload_binding_sha256': hashlib.sha256(previous).hexdigest(),
        'lean_module_sha256': {n: hashlib.sha256((FORMAL / 'LNF/Reducible' / (n + '.lean')).read_bytes()).hexdigest() for n in MODULES},
        'proof_roots': roots, 'literal_paired_source_fragments': anchors, 'actual_cleanup_guards': guards,
        'paired_storage': 'CallerGraphStorage holds ordinary BEFORE Tree/clock storage and BOTH actual current successor/predecessor dictionary registries. Native fresh set/store, key deletion and membership methods derive both produced registries, including aliased set cells. The second receiver is looked up AFTER the first method, as in source; its original pointer follows actual native set/dictionary separation. No future registry/receiver/output certificate.',
        'saved_payloads': 'Actual graph reads derive current dictionary/private5 and set/private6 roles; mutation/fresh creation/missing/present/isolated/connected/root cleanup fragments derive saved PAYLOAD and owner frames for actual snapshot-created7/30/31/32/33/34 objects. Every six-field value/absence/key/list order and registry transports from these frames. DFS remove_node_dfs including Tree root removal, leaf guard, child/parent deletes, actual current-end range clock shifts, reverse deletes and interval-key delete protects saved payloads through source-derived current receiver owners.',
        'edge_data': 'Every actual set address/candidate has a universal membership effect for literal succ[x].method(y) THEN pred[y].method(x). Both dictionary objects, key order and cell pointers remain unchanged. Under ordinary original edge absence, actual add then remove/discard recovers ALL heap set memberships; under original presence, remove then add likewise. Aliased set receivers are permitted in finite successful normal runs. Native remove requires membership; normal remove-to-discard projection preserves its actual stronger guard. These graph-only fragments do not erase interposed probes/callbacks.',
        'new_node_data': 'Actual fresh empty set allocation then pointer store derives both new cell identities, [] payloads, complete dictionary maps and append/overwrite key order. Actual paired key deletes derive exact map absence and erase key order. Fresh node creation then graph-key deletion derives original BOTH dictionary objects/order from ordinary before absent-key/fresh-native-order and distinct-outer-container facts; detached freshly allocated cells remain live in the logical heap. Whole new-node DFS-clock/LNF/UF rollback is NOT inferred.',
        'source_binding_scope': 'Frozen full source ASTs/templates and34 preceding bindings retained. Consecutive fragments are checked in actual verify _red_seq_add/_red_seq_rem, graph.timing_test and UFHybridLNF insert_edge/add_node/remove_node. Actual root/presence/len(pred)==0/len(succ)==0 cleanup expression source order checked. Model includes the graph component of these source fragments; complete caller interleaving/callback/rejection semantics is still required. No source/checker/paper changes.',
        'domain': 'Finite successful normal native integer-key dictionary/set and default Tree flag domain. Ordinary current BOTH registries, original edge guards, native fresh-key order facts and distinct successor/predecessor outer dictionaries for new-node data recovery are explicit BEFORE inputs. Caller constructor derivation of the complete pair domain and source/native acceptance remain open. Arbitrary changed native set enumeration is permitted, so set iteration-order/physical bitwise restoration is NOT claimed from membership equality. Old detached arrays retain current probe values and restored cells are fresh, as previously proved.',
        'actual_paired_graph_saved_payload_protection_in_current_domain': True,
        'actual_second_receiver_before_pointer_derived': True,
        'actual_add_remove_discard_and_remove_add_whole_set_membership_recovery': True,
        'actual_graph_node_creation_and_key_delete_data_order_in_current_domain': True,
        'fresh_node_graph_dictionary_recovery_with_ordinary_before_inputs': True,
        'complete_default_DFS_node_cleanup_saved_payload_protection': True,
        'full_graph_and_probe_interleaving_bound': False,
        'whole_new_node_DFS_LNF_UF_rejection_rollback_proved': False,
        'caller_constructor_full_predecessor_registry_domain_derived': False,
        'native_set_iteration_order_and_bitwise_heap_recovery_proved': False,
        'every_caller_rejection_and_graph_new_node_rollback_complete': False,
        'UF_fallback_rebuild_exact_original_jungle_proved': False,
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'review': 'DFS_CALLER_GRAPH_REVIEW.md reviews entire exact snapshot/D3 scope. Named paired graph mutation/membership/pointer/key-order and saved-payload/node-cleanup component clauses closed in ordinary before domains. Entire statuses partial, both papers incomplete, Goal active.',
        'next_scope': 'Bind actual graph/probe/capture/restore/node callback chronology with full graph data frames and derive original-clock/tree recovery for new caller nodes; complete current predecessor registry/caller operand domain. Then every harness/dom/UF rejection/offline-check/rethrow and LNF precommit, UF fallback exact pre-jungle proof or preserved kernel-refutation/minimal correction. No idempotence, unchanged-after, consistent-rebuild-equals-old, accepted selector/oracle or desired final jungle premise. Preserve all old proofs/axioms/inputs/editions/counterexamples/corrections/retractions/checkers/caps/native/physical/cost/sort/termination gaps. D1/D2 and repair/caller next, reducible first.'
    }, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = products()
    path = FORMAL / 'DFS_CALLER_GRAPH_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'Caller graph fragment/data/domain binding differs')
    print('Whole frozen templates and34 prior bindings passed;56 paired graph/node payload/data roots matched;whole caller/rejection/native scope partial')


if __name__ == '__main__':
    main()
