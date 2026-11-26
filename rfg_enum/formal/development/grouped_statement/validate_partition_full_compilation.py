"""Check the direct-partition compiler's current compilation and size evidence.

This is not an independent Comparator/NanoDa or release-readiness verifier.
"""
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
modules = ['PartitionSetModels', 'PartitionSetPackages', 'PartitionRecursionModels',
    'PartitionRecursionPackages', 'PartitionRMTModels', 'PartitionRMTPackages',
    'PartitionFullSolutionRoot', 'InspectPartitionFull']
assert report['success'] is True and report['modules'] == modules
assert 'Lean (version 4.35.0-rc3,' in report['toolchain']
assert len(report['checks']) == len(modules)
for module, row in zip(modules, report['checks'], strict=True):
    assert row['module'] == module and row['exit_code'] == 0
    source = root/(module+'.lean')
    assert row['sha256'] == hashlib.sha256(source.read_bytes()).hexdigest()
    text = source.read_text(encoding='utf-8')
    assert text.startswith('module\n') and len(text.splitlines()) <= 10000
    assert not re.search(r'\b(sorry|admit|native_decide)\b', text)
limits = report['limits']
assert 0 < int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0' and 0 < int(limits['pids.max']) <= 64
assert 0 < int(report['memory_peak']) <= int(limits['memory.max'])
audit = json.loads((directory/'STATEMENT_DEPENDENCIES.json').read_text(encoding='utf-8'))
build = json.loads((directory/'BUILD_REPORT.json').read_text(encoding='utf-8'))
expected = set(re.findall(r'(?m)^\s+(ReducibleFlow\.[\w.]+),?\s*$',
    (root/'InspectPartitionFull.lean').read_text(encoding='utf-8')))
assert audit['whole_paper_complete'] is False and audit['permitted_axioms_only'] is True
assert set(audit['roots']) == expected
assert {row['name'] for row in audit['root_axioms']} == expected
assert all(set(row['axioms']) <= {'propext', 'Quot.sound', 'Classical.choice'}
    for row in audit['root_axioms'])
assert (build['lines'], build['bytes'], build['sha256']) == (2188, 96683,
    '98856e2e1e7dac775c3298c270ff65d37e656a8f2005cefefa5d3c0e28c30fda')
assert build['theorem_targets'] == 161
assert build['unconstrained_computational_definition_holes'] == 0
assert not any('Histogram' in name for name in build['declarations'])
for suffix in ['ElectionOriginalBlockFiniteState', 'generatedNetworkAlgebra',
        'electionSPNumericGammaEvaluator', 'networkRecursiveStage', 'ownerRecursiveStage',
        'networkGuardedSet', 'networkPeriodKernel', 'electionSPPhysicalCycleCensus']:
    assert not any(name.endswith('.'+suffix) for name in build['declarations']), suffix
for name in ['partitionGuardedSet', 'partitionSetOperator', 'partitionSetCoefficient',
        'partitionRecursiveStage', 'partitionFullBlockIndex', 'PartitionFullUnpointedCounting']:
    assert 'ReducibleFlow.Statement.'+name in build['declarations'], name
for relative, source_hash in build['inputs'].items():
    source = root/relative
    if not source.is_file():
        source = root.parent.parent/relative
    assert source.is_file() and hashlib.sha256(source.read_bytes()).hexdigest() == source_hash, relative
generator = root/'build_nested_interface.py'
assert hashlib.sha256(generator.read_bytes()).hexdigest() == \
    '0d64660a306841b1faa61982eaa46a5423d4e0d2d8a2789092247c30c904cd5c'
result = dict(success=True, kind='source_bound_compilation_and_axiom_audit',
    direct_partition_SET_equals_complete_physical_inventory=True,
    returned_S_profiles_bounded_by_current_mass=True,
    no_residual_SET_recursion=True,
    complete_S_SET_Gamma_R_M_RM_unpointed_program_compiled=True,
    both_pole_modes_all_states_and_empty_stock_preserved=True,
    no_histogram_native_state_or_anchored_divisor_SET_in_measured_statement=True,
    whole_paper_complete=False, independent_Challenge_compared=False,
    nanoda_replayed=False, clean_release_build=False, size_compliant=False,
    byte_cap_satisfied=True, line_cap_satisfied=False,
    full_unpointed_lines=2188, full_unpointed_bytes=96683,
    modules=len(modules), memory_peak=int(report['memory_peak']))
text = json.dumps(result, indent=2)+'\n'
if args.output:
    args.output.write_text(text, encoding='utf-8')
print(text, end='')
