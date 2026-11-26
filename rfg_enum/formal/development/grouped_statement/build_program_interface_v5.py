"""v4 extraction plus narrowly checked, proof-irrelevant port repairs.

The frozen v4 generator is unchanged. This wrapper inserts one AST hook
before dependency ordering; no emitter, target set, source-size guard,
computation-hole rule or official verifier setting is relaxed.
"""
from pathlib import Path
import ast
import json
from proof_port_repairs import apply_repairs

ROOT = Path(__file__).resolve().parent
TEMPLATE = ROOT/'build_program_interface_v4.py'


def hooked_tree():
    tree = ast.parse(TEMPLATE.read_text(encoding='utf-8'))
    candidates = [index for index, node in enumerate(tree.body) if isinstance(node, ast.Assign)
        and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
        and node.targets[0].id == 'dependencies']
    assert len(candidates) == 1
    hook = ast.parse('proof_port_repair_log = apply_proof_port_repairs(selected, compiled_declarations, inputs, syntax.masked)').body[0]
    tree.body.insert(candidates[0], hook)
    return ast.fix_missing_locations(tree)


if __name__ == '__main__':
    environment = dict(__name__='__main__', __file__=str(TEMPLATE),
        __doc__=__doc__, apply_proof_port_repairs=apply_repairs)
    exec(compile(hooked_tree(), str(TEMPLATE), 'exec'), environment)
    output = environment['out']/'BUILD_REPORT.json'
    report = json.loads(output.read_text(encoding='utf-8'))
    report['proof_port_repairs'] = environment['proof_port_repair_log']
    report['proof_port_protocol'] = dict(
        source_template='build_program_interface_v4.py',
        omitted_audit_roots=[], omitted_theorem_targets=[],
        computed_fields_erased=False,
        solution_sources_modified=False,
        independent_comparator_pass=False)
    output.write_bytes((json.dumps(report, indent=2)+'\n').encode('utf-8'))
