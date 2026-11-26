"""Literal v9/v11 emission with the canonical Mathlib determinant import.

The standard determinant is library vocabulary, not a project-local import
or an unspecified operation. No theorem/data body or target is rewritten.
Frozen prior builders and receipts remain unchanged. Full layer subjects
keep their already verified compatible universe order.
"""
from pathlib import Path
import ast
import hashlib
import json
from build_program_interface_v7 import stock_tree,TEMPLATE
from build_program_interface_v11 import FULL_ORDER,full_universe_order
import build_program_interface_v9 as previous

ROOT = Path(__file__).resolve().parent
IMPORT = 'Mathlib.LinearAlgebra.Matrix.Determinant.Basic'


def determinant_universe_order(universes):
    if 'q' in universes:
        return full_universe_order(universes)
    return sorted(universes)


def determinant_tree():
    tree = stock_tree()
    replaced = 0
    for node in ast.walk(tree):
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id=='sorted' \
                and len(node.args)==1 and isinstance(node.args[0],ast.Name) and node.args[0].id=='universes':
            node.func.id = 'determinant_universe_order'
            replaced += 1
    assert replaced==1
    positions = [i for i,node in enumerate(tree.body) if isinstance(node,ast.Assign)
        and any(isinstance(target,ast.Name) and target.id=='chunks' for target in node.targets)]
    assert len(positions)==1
    hook = ast.parse("chunks[0] = chunks[0].replace('module\\n', "
        +repr('module\npublic import '+IMPORT+'\n')+", 1)").body[0]
    tree.body.insert(positions[0]+1,hook)
    return ast.fix_missing_locations(tree)


if __name__=='__main__':
    environment = dict(__name__='__main__',__file__=str(TEMPLATE),__doc__=__doc__,
        apply_proof_port_repairs=previous.apply_repairs,
        determinant_universe_order=determinant_universe_order)
    exec(compile(determinant_tree(),str(TEMPLATE),'exec'),environment)
    output = environment['out']/'BUILD_REPORT.json'
    report = json.loads(output.read_text(encoding='utf-8'))
    for name in ('build_program_interface_v7.py','build_program_interface_v8.py',
            'build_program_interface_v9.py','build_program_interface_v10.py',
            'build_program_interface_v11.py','build_program_interface_v12.py'):
        report['inputs'][name] = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    report['proof_port_repairs'] = environment['proof_port_repair_log']
    report['additional_canonical_imports'] = ['Mathlib.Data.Finsupp.Basic',IMPORT]
    report['source_arithmetic_contexts'] = previous.CONTEXTS
    report['source_universe_order'] = determinant_universe_order(environment['universes'])
    report['proof_port_protocol'] = dict(source_template='build_program_interface_v4.py',
        omitted_audit_roots=[],omitted_theorem_targets=[],computed_fields_erased=False,
        solution_sources_modified=False,independent_comparator_pass=False,
        native_sigma_completeness_statement_retained=True,complete_native_sigma_definition_retained=True,
        local_source_arithmetic_contexts_retained=True,standard_determinant_import_only=True)
    output.write_bytes((json.dumps(report,indent=2)+'\n').encode('utf-8'))
