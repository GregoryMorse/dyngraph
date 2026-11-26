"""Retain the new scalar modules' actual local arithmetic instance context.

The literal emitter and v8 proof/source prerequisites are unchanged. This
adds only the explicitly present source attribute to the enclosing section;
no declaration body, target or computational-hole rule is changed.
"""
from pathlib import Path
import hashlib
import json
from build_program_interface_v7 import stock_tree, TEMPLATE
from build_program_interface_v8 import apply_repairs as previous_repairs
from proof_port_repairs import digest

ROOT = Path(__file__).resolve().parent
ATTRIBUTE = 'attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat'
MODULES = {'ScalarDegreeCoverModels','ScalarDegreeColumns','ScalarDegreeRows','ScalarDegreeLiftPackages'}
CONTEXTS = []


def retain_context(declaration, source):
    assert source.count(ATTRIBUTE) == 1
    assert ATTRIBUTE not in declaration['context']
    before = declaration['text']
    declaration['context'] = (declaration['context']+'\n'+ATTRIBUTE).strip()
    assert declaration['text'] == before
    return digest(before)


def apply_repairs(selected, declarations, inputs, mask):
    repairs = previous_repairs(selected,declarations,inputs,mask)
    for name in selected:
        # The frozen emitter also creates compatibility aliases (for example
        # sShift) that have no native declaration row. They are not scalar
        # source declarations and must keep their original emitter context.
        module = declarations.get(name, {}).get('source_module')
        if module not in MODULES:
            continue
        path = ROOT/(module+'.lean')
        body_sha = retain_context(selected[name],path.read_text(encoding='utf-8'))
        CONTEXTS.append(dict(owner=name,source_module=module,attribute=ATTRIBUTE,
            declaration_body_unchanged_sha256=body_sha))
    inputs[Path(__file__).name] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    return repairs


if __name__ == '__main__':
    environment = dict(__name__='__main__',__file__=str(TEMPLATE),
        __doc__=__doc__,apply_proof_port_repairs=apply_repairs)
    exec(compile(stock_tree(),str(TEMPLATE),'exec'),environment)
    output = environment['out']/'BUILD_REPORT.json'
    report = json.loads(output.read_text(encoding='utf-8'))
    for name in ('build_program_interface_v7.py','build_program_interface_v8.py','build_program_interface_v9.py'):
        report['inputs'][name] = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    report['proof_port_repairs'] = environment['proof_port_repair_log']
    report['additional_canonical_imports'] = ['Mathlib.Data.Finsupp.Basic']
    report['source_arithmetic_contexts'] = CONTEXTS
    report['proof_port_protocol'] = dict(source_template='build_program_interface_v4.py',
        omitted_audit_roots=[],omitted_theorem_targets=[],computed_fields_erased=False,
        solution_sources_modified=False,independent_comparator_pass=False,
        native_sigma_completeness_statement_retained=True,complete_native_sigma_definition_retained=True,
        local_source_arithmetic_contexts_retained=True)
    output.write_bytes((json.dumps(report,indent=2)+'\n').encode('utf-8'))
