"""Preserve literal native listing data and its proof-producing expressions.

The v7 emitter, all data bodies and all theorem/auxiliary targets are retained.
The two source proof prerequisites are retained as proposition targets.
This repairs exact comparison, not a mathematical statement or an algorithm.
"""
from pathlib import Path
import hashlib
import json
from build_program_interface_v7 import stock_tree, TEMPLATE
from registry_proof_port_repairs import apply_repairs as previous_repairs
from proof_port_repairs import digest
from prepare_sigma_port_report import PREREQUISITES

ROOT = Path(__file__).resolve().parent
OWNER = 'ReducibleFlow.Formal.sigmaListing'


def native_sigma_certificate(text):
    """Guard and retain the complete original definition byte for byte."""
    certificate = ('  nodup := listSigma_nodup first.nodup (fun a => (second a).nodup)\n'
        '  complete := fun value => mem_listSigma.mpr\n'
        '    ⟨first.complete value.fst, (second value.fst).complete value.snd⟩\n')
    data, marker, suffix = text.partition(certificate)
    assert marker and not suffix.strip()
    assert text.count('  nodup :=') == text.count('  complete :=') == 1
    return text,digest(data)


def apply_repairs(selected, declarations, inputs, mask):
    original = selected[OWNER]['text'] if OWNER in selected else None
    log = previous_repairs(selected, declarations, inputs, mask)
    if OWNER in selected:
        assert all(name in selected and declarations[name]['kind'] == 'theorem' for name in PREREQUISITES)
        row = next(row for row in log if row['owner'] == OWNER)
        before = selected[OWNER]['text']
        after, data = native_sigma_certificate(original)
        assert data == row['unchanged_data_component_sha256']
        selected[OWNER]['text'] = after
        row.update(previous_proof_port_sha256=digest(before), repaired_sha256=digest(after),
            native_completeness_statement_retained=True,complete_native_definition_retained=True,
            kind='Literal native FiniteListing data and both original proof expressions',
            source_proof_prerequisites_retained=PREREQUISITES)
    for name in ('build_program_interface_v8.py','prepare_sigma_port_report.py'):
        inputs[name] = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    return log


if __name__ == '__main__':
    environment = dict(__name__='__main__', __file__=str(TEMPLATE),
        __doc__=__doc__, apply_proof_port_repairs=apply_repairs)
    exec(compile(stock_tree(), str(TEMPLATE), 'exec'), environment)
    output = environment['out']/'BUILD_REPORT.json'
    report = json.loads(output.read_text(encoding='utf-8'))
    for name in ('build_program_interface_v7.py','build_program_interface_v8.py'):
        report['inputs'][name] = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    report['proof_port_repairs'] = environment['proof_port_repair_log']
    report['additional_canonical_imports'] = ['Mathlib.Data.Finsupp.Basic']
    report['proof_port_protocol'] = dict(source_template='build_program_interface_v4.py',
        omitted_audit_roots=[], omitted_theorem_targets=[], computed_fields_erased=False,
        solution_sources_modified=False, independent_comparator_pass=False,
        native_sigma_completeness_statement_retained=True,complete_native_sigma_definition_retained=True)
    output.write_bytes((json.dumps(report, indent=2)+'\n').encode('utf-8'))
