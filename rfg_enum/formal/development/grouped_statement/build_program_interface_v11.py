"""Extend the verified layer order to the full subject's extra universe z.

The fitting v10 component and all its evidence remain frozen. This full
over-cap development draft is not an official whole-subject comparison.
"""
from pathlib import Path
import hashlib
import json
from build_program_interface_v10 import layer_tree,TEMPLATE,NATIVE_ORDER,SOURCES
import build_program_interface_v9 as previous

ROOT = Path(__file__).resolve().parent
FULL_ORDER = NATIVE_ORDER+['z']


def full_universe_order(universes):
    assert set(universes)==set(FULL_ORDER),('Unexpected full-subject universes',universes)
    for module,order in SOURCES.items():
        path = ROOT/(module+'.lean')
        if not path.is_file():
            path = ROOT.parent.parent/(module+'.lean')
        assert 'universe '+' '.join(order)+'\n' in path.read_text(encoding='utf-8')
        assert [name for name in FULL_ORDER if name in order]==order
    return FULL_ORDER


if __name__ == '__main__':
    environment = dict(__name__='__main__',__file__=str(TEMPLATE),__doc__=__doc__,
        apply_proof_port_repairs=previous.apply_repairs,layer_universe_order=full_universe_order)
    exec(compile(layer_tree(),str(TEMPLATE),'exec'),environment)
    output = environment['out']/'BUILD_REPORT.json'
    report = json.loads(output.read_text(encoding='utf-8'))
    for name in ('build_program_interface_v7.py','build_program_interface_v8.py',
            'build_program_interface_v9.py','build_program_interface_v10.py','build_program_interface_v11.py'):
        report['inputs'][name] = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    report['proof_port_repairs'] = environment['proof_port_repair_log']
    report['additional_canonical_imports'] = ['Mathlib.Data.Finsupp.Basic']
    report['source_arithmetic_contexts'] = previous.CONTEXTS
    report['source_universe_order'] = FULL_ORDER
    report['source_universe_order_basis'] = SOURCES
    report['proof_port_protocol'] = dict(source_template='build_program_interface_v4.py',
        omitted_audit_roots=[],omitted_theorem_targets=[],computed_fields_erased=False,
        solution_sources_modified=False,independent_comparator_pass=False,
        native_sigma_completeness_statement_retained=True,complete_native_sigma_definition_retained=True,
        local_source_arithmetic_contexts_retained=True,native_layer_universe_order_restored=True)
    output.write_bytes((json.dumps(report,indent=2)+'\n').encode('utf-8'))
