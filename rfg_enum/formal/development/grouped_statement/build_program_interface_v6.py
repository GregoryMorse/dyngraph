"""Frozen v4/v5 emission with additional typed registry-helper proof ports."""
from pathlib import Path
import json
from build_program_interface_v5 import hooked_tree, TEMPLATE
from registry_proof_port_repairs import apply_repairs


if __name__ == '__main__':
    environment = dict(__name__='__main__', __file__=str(TEMPLATE),
        __doc__=__doc__, apply_proof_port_repairs=apply_repairs)
    exec(compile(hooked_tree(), str(TEMPLATE), 'exec'), environment)
    output = environment['out']/'BUILD_REPORT.json'
    report = json.loads(output.read_text(encoding='utf-8'))
    report['proof_port_repairs'] = environment['proof_port_repair_log']
    report['proof_port_protocol'] = dict(source_template='build_program_interface_v4.py',
        omitted_audit_roots=[], omitted_theorem_targets=[], computed_fields_erased=False,
        solution_sources_modified=False, independent_comparator_pass=False)
    output.write_bytes((json.dumps(report, indent=2)+'\n').encode('utf-8'))
