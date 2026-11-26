"""Validate source-bound compilation/axiom evidence, not Palomar readiness."""
from pathlib import Path
import argparse
import hashlib
import json
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('directory', type=Path)
parser.add_argument('--output', type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
directory = args.directory.resolve()
report = json.loads((directory/'COMPILATION.json').read_text(encoding='utf-8'))
audit = json.loads((directory/'STATEMENT_DEPENDENCIES.json').read_text(encoding='utf-8'))
build = json.loads((directory/'BUILD_REPORT.json').read_text(encoding='utf-8'))
modules = ['NetworkRingModels', 'NetworkRingPackages', 'NetworkMarkedModels',
    'NetworkMarkedPackages', 'NetworkIncidenceModels', 'NetworkIncidenceSupport',
    'NetworkIncidencePackages', 'NetworkUnpointedModels', 'NetworkUnpointedPackages',
    'NetworkUnpointedSolutionRoot', 'InspectNetworkUnpointed']
assert report['success'] is True and report['modules'] == modules
assert 'Lean (version 4.35.0-rc3,' in report['toolchain']
assert len(report['checks']) == len(modules)
for module, row in zip(modules, report['checks'], strict=True):
    assert row['module'] == module and row['exit_code'] == 0
    source = root/(module+'.lean')
    assert row['sha256'] == hashlib.sha256(source.read_bytes()).hexdigest()
    text = source.read_text(encoding='utf-8')
    assert text.startswith('module\n') and len(text.splitlines()) <= 10000
    assert not re.search(r'(?m)^\s*(?:axiom\b|.*:=\s*by\s+(?:sorry|admit)\b)', text)
limits = report['limits']
assert 0 < int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0' and 0 < int(limits['pids.max']) <= 64
assert 0 < int(report['memory_peak']) <= int(limits['memory.max'])
expected = set(re.findall(r'(?m)^\s+(ReducibleFlow\.[\w.]+),?\s*$',
    (root/'InspectNetworkUnpointed.lean').read_text(encoding='utf-8')))
assert 'ReducibleFlow.Statement.finite_algebra_unpointed_counting_package' in expected
assert audit['whole_paper_complete'] is False and audit['permitted_axioms_only'] is True
assert set(audit['roots']) == expected
assert {row['name'] for row in audit['root_axioms']} == expected
assert all(set(row['axioms']) <= {'propext', 'Quot.sound', 'Classical.choice'}
    for row in audit['root_axioms'])
assert build['unconstrained_computational_definition_holes'] == 0
for relative, digest in build['inputs'].items():
    path = root/relative
    if not path.is_file():
        path = root.parent.parent/relative
    assert path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == digest, relative
assert (build['lines'], build['bytes']) == (2732, 122454)
assert build['sha256'] == '171be64b860fb218504c6d465cade66798d510864dcc3cbed6fe0b2405718221'
assert not any(name in build['declarations'] for name in [
    'ReducibleFlow.Formal.ElectionOriginalBlockFiniteState',
    'ReducibleFlow.Statement.generatedNetworkAlgebra',
    'ReducibleFlow.Formal.electionSPNumericGammaEvaluator'])
result = dict(success=True, kind='source_bound_compilation_and_axiom_audit',
    full_R_M_RM_program_compiled=True, full_unpointed_program_compiled=True,
    zero_support_restriction_proved=True, all_order_physical_coefficients_compiled=True,
    cutoff_and_derangement_refinements_compiled=True, whole_paper_complete=False,
    independent_Challenge_compared=False, nanoda_replayed=False, clean_release_build=False,
    size_compliant=False, independent_lines=build['lines'], independent_bytes=build['bytes'],
    modules=len(modules), memory_peak=int(report['memory_peak']))
text = json.dumps(result, indent=2)+'\n'
if args.output:
    args.output.write_text(text, encoding='utf-8')
print(text, end='')
