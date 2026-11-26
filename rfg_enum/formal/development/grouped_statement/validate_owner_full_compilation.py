"""Bind the histogram-free owner compiler reports to current sources."""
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
modules = ['OwnerSeriesModels', 'OwnerOrdinaryPackages', 'OwnerReflectedPackages',
    'OwnerJointModels', 'OwnerJointPackages', 'OwnerJointBounds', 'OwnerRecursionModels',
    'OwnerRecursionPackages', 'OwnerRecursionSolutionRoot', 'InspectOwnerRecursion',
    'OwnerRMTModels', 'OwnerRMTOpenPackages', 'OwnerRMTPackages', 'OwnerFullSolutionRoot', 'InspectOwnerFull']
assert report['success'] is True and report['modules'] == modules
assert 'Lean (version 4.35.0-rc3,' in report['toolchain']
assert len(report['checks']) == len(modules)
for module, row in zip(modules, report['checks'], strict=True):
    assert row['module'] == module and row['exit_code'] == 0
    source = root/(module+'.lean')
    assert row['sha256'] == hashlib.sha256(source.read_bytes()).hexdigest()
    text = source.read_text(encoding='utf-8')
    assert text.startswith('module\n') and len(text.splitlines()) <= 10000
limits = report['limits']
assert 0 < int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0' and 0 < int(limits['pids.max']) <= 64
assert 0 < int(report['memory_peak']) <= int(limits['memory.max'])
scopes = [('owner_recursion', 'InspectOwnerRecursion', 1617, 70408,
    '93043a5a511b050e110d10f293530c4894ad4d67c476cdd2d18adc12275550a7'),
    ('owner_full', 'InspectOwnerFull', 2399, 105786,
    'ea0a59b87c48268e254e314b17567be0a02a4d578f3059d782eb03429f951570')]
for name, inspector, lines, size, digest in scopes:
    folder = root/name
    audit = json.loads((folder/'STATEMENT_DEPENDENCIES.json').read_text(encoding='utf-8'))
    build = json.loads((folder/'BUILD_REPORT.json').read_text(encoding='utf-8'))
    expected = set(re.findall(r'(?m)^\s+(ReducibleFlow\.[\w.]+),?\s*$',
        (root/(inspector+'.lean')).read_text(encoding='utf-8')))
    assert audit['whole_paper_complete'] is False and audit['permitted_axioms_only'] is True
    assert set(audit['roots']) == expected
    assert {row['name'] for row in audit['root_axioms']} == expected
    assert all(set(row['axioms']) <= {'propext', 'Quot.sound', 'Classical.choice'} for row in audit['root_axioms'])
    assert (build['lines'], build['bytes'], build['sha256']) == (lines, size, digest)
    assert build['unconstrained_computational_definition_holes'] == 0
    assert not any('Histogram' in declaration for declaration in build['declarations'])
    assert not any(declaration.endswith(('.ElectionOriginalBlockFiniteState',
        '.generatedNetworkAlgebra', '.electionSPNumericGammaEvaluator', '.networkRecursiveStage'))
        for declaration in build['declarations'])
    for relative, source_hash in build['inputs'].items():
        source = root/relative
        if not source.is_file():
            source = root.parent.parent/relative
        assert source.is_file() and hashlib.sha256(source.read_bytes()).hexdigest() == source_hash, relative
result = dict(success=True, kind='source_bound_compilation_and_axiom_audit',
    ordinary_and_reflected_S_physical_correctness_compiled=True,
    all_owner_Gamma_queries_strictly_smaller_proved=True,
    closed_histogram_free_S_SET_Gamma_program_compiled=True,
    complete_R_M_RM_and_unpointed_substitution_compiled=True,
    no_histogram_or_native_state_encoding_in_measured_statements=True,
    whole_paper_complete=False, independent_Challenge_compared=False,
    nanoda_replayed=False, clean_release_build=False, size_compliant=False,
    recursion_lines=1617, recursion_bytes=70408, full_unpointed_lines=2399,
    full_unpointed_bytes=105786, modules=len(modules), memory_peak=int(report['memory_peak']))
text = json.dumps(result, indent=2)+'\n'
if args.output:
    args.output.write_text(text, encoding='utf-8')
print(text, end='')
