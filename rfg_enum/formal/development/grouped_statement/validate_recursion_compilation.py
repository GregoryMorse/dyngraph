"""Bind current compile/axiom reports to the closed numeric program, not a release."""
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
modules = ['NetworkSeriesModels', 'NetworkSeriesPackages', 'NetworkSetModels',
    'NetworkSetPackages', 'NetworkRecursionModels', 'NetworkRecursionPackages',
    'NetworkRecursionSolutionRoot', 'InspectNetworkRecursion']
assert report['success'] is True and report['modules'] == modules
assert 'Lean (version 4.35.0-rc3,' in report['toolchain']
assert len(report['checks']) == len(modules)
for module, row in zip(modules, report['checks'], strict=True):
    assert row['module'] == module and row['exit_code'] == 0
    source = root/(module+'.lean')
    assert row['sha256'] == hashlib.sha256(source.read_bytes()).hexdigest()
    assert source.read_text(encoding='utf-8').startswith('module\n')
    assert len(source.read_bytes().splitlines()) <= 10000
limits = report['limits']
assert 0 < int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0' and 0 < int(limits['pids.max']) <= 64
assert 0 < int(report['memory_peak']) <= int(limits['memory.max'])
assert audit['whole_paper_complete'] is False and audit['permitted_axioms_only'] is True
expected = set(re.findall(r'(?m)^\s+(ReducibleFlow\.[\w.]+),?\s*$',
    (root/'InspectNetworkRecursion.lean').read_text(encoding='utf-8')))
assert {'ReducibleFlow.Statement.uniform_finite_network_counting_package',
    'ReducibleFlow.Statement.network_recursive_stage_equation',
    'ReducibleFlow.Statement.network_state_finite',
    'ReducibleFlow.Statement.network_reflection_finite'} <= expected
assert set(audit['roots']) == expected
assert {row['name'] for row in audit['root_axioms']} == expected
assert all(set(row['axioms']) <= {'propext', 'Quot.sound', 'Classical.choice'}
    for row in audit['root_axioms'])
result = dict(success=True, kind='source_bound_compilation_and_axiom_audit',
    closed_S_SET_Gamma_program_compiled=True, all_mass_physical_correctness_compiled=True,
    native_evaluator_bridges_compiled=True, whole_paper_complete=False,
    independent_Challenge_compared=False, nanoda_replayed=False, clean_release_build=False,
    modules=len(modules), memory_peak=int(report['memory_peak']))
text = json.dumps(result, indent=2)+'\n'
if args.output:
    args.output.write_text(text, encoding='utf-8')
print(text, end='')
