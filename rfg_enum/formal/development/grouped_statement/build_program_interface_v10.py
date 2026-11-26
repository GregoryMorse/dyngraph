"""Restore the shared native layer universe order; leave all terms literal.

The layer source uses u,w,q; the current models use u,v,w. Their compatible
common order is u,v,w,q, not v4's alphabetical q,u,v,w. No declaration,
target, hypothesis, proof field or computation-hole rule is changed.
"""
from pathlib import Path
import ast
import hashlib
import json
from build_program_interface_v7 import stock_tree, TEMPLATE
import build_program_interface_v9 as previous

ROOT = Path(__file__).resolve().parent
NATIVE_ORDER = ['u','v','w','q']
SOURCES = {'LayerOptionalEdgeBijection':['u','w','q'],
    'LayerRegimeProductSieve':['u','w','q'],'FactoredLayerModels':['u','v','w']}


def layer_universe_order(universes):
    assert set(universes)==set(NATIVE_ORDER), ('Unexpected universe scope',universes)
    for module,order in SOURCES.items():
        path = ROOT/(module+'.lean')
        if not path.is_file():
            path = ROOT.parent.parent/(module+'.lean')
        assert 'universe '+' '.join(order)+'\n' in path.read_text(encoding='utf-8')
        assert [name for name in NATIVE_ORDER if name in order]==order
    return NATIVE_ORDER


def layer_tree():
    tree = stock_tree()
    replaced = 0
    for node in ast.walk(tree):
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id=='sorted' \
                and len(node.args)==1 and isinstance(node.args[0],ast.Name) and node.args[0].id=='universes':
            node.func.id='layer_universe_order'
            replaced += 1
    assert replaced==1
    return ast.fix_missing_locations(tree)


if __name__ == '__main__':
    environment = dict(__name__='__main__',__file__=str(TEMPLATE),__doc__=__doc__,
        apply_proof_port_repairs=previous.apply_repairs,layer_universe_order=layer_universe_order)
    exec(compile(layer_tree(),str(TEMPLATE),'exec'),environment)
    output = environment['out']/'BUILD_REPORT.json'
    report = json.loads(output.read_text(encoding='utf-8'))
    for name in ('build_program_interface_v7.py','build_program_interface_v8.py',
            'build_program_interface_v9.py','build_program_interface_v10.py'):
        report['inputs'][name] = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    report['proof_port_repairs'] = environment['proof_port_repair_log']
    report['additional_canonical_imports'] = ['Mathlib.Data.Finsupp.Basic']
    report['source_arithmetic_contexts'] = previous.CONTEXTS
    report['source_universe_order'] = NATIVE_ORDER
    report['source_universe_order_basis'] = SOURCES
    report['proof_port_protocol'] = dict(source_template='build_program_interface_v4.py',
        omitted_audit_roots=[],omitted_theorem_targets=[],computed_fields_erased=False,
        solution_sources_modified=False,independent_comparator_pass=False,
        native_sigma_completeness_statement_retained=True,complete_native_sigma_definition_retained=True,
        local_source_arithmetic_contexts_retained=True,native_layer_universe_order_restored=True)
    output.write_bytes((json.dumps(report,indent=2)+'\n').encode('utf-8'))
