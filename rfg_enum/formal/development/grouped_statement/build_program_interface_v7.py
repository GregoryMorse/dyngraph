"""Exact v6 statement emission with the canonical finite-support import.

No project definition is imported by Challenge. No statement, target,
computation-hole rule or source-size guard is changed. Frozen v4/v5/v6
generators and their existing evidence remain unchanged.
"""
from pathlib import Path
import ast
import hashlib
import json
from build_program_interface_v5 import hooked_tree, TEMPLATE
from registry_proof_port_repairs import apply_repairs


def stock_tree():
    tree = hooked_tree()
    indices = [index for index, node in enumerate(tree.body) if isinstance(node, ast.Assign)
        and any(isinstance(target, ast.Name) and target.id == 'chunks' for target in node.targets)]
    assert len(indices) == 1
    hook = ast.parse("chunks[0] = chunks[0].replace('module\\n', 'module\\npublic import Mathlib.Data.Finsupp.Basic\\n', 1)").body[0]
    tree.body.insert(indices[0]+1, hook)
    return ast.fix_missing_locations(tree)


if __name__ == '__main__':
    environment = dict(__name__='__main__', __file__=str(TEMPLATE),
        __doc__=__doc__, apply_proof_port_repairs=apply_repairs)
    exec(compile(stock_tree(), str(TEMPLATE), 'exec'), environment)
    output = environment['out']/'BUILD_REPORT.json'
    report = json.loads(output.read_text(encoding='utf-8'))
    report['inputs'][Path(__file__).name] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['proof_port_repairs'] = environment['proof_port_repair_log']
    report['additional_canonical_imports'] = ['Mathlib.Data.Finsupp.Basic']
    report['proof_port_protocol'] = dict(source_template='build_program_interface_v4.py',
        omitted_audit_roots=[], omitted_theorem_targets=[], computed_fields_erased=False,
        solution_sources_modified=False, independent_comparator_pass=False)
    output.write_bytes((json.dumps(report, indent=2)+'\n').encode('utf-8'))
