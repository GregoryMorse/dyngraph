"""Bind current frame and some-election compilation/size evidence to sources.

These checks do not claim Comparator/NanoDa or Palomar size compliance.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('scope', choices=['frame_population', 'some_election_compiler'])
parser.add_argument('--output', type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
scopes = {
    'frame_population': dict(modules=['FramePopulationModels', 'FramePopulationPackages',
        'FramePopulationSolutionRoot', 'InspectFramePopulation'],
        inspector='InspectFramePopulation', lines=2077, size=92590, targets=145,
        digest='ccdc2da050882bfb6c6dc45d8b30e55f8a4e9e9f5145ae17c84c8888ba2307d8'),
    'some_election_compiler': dict(modules=['GammaCompilerModels', 'GammaCompilerBounds',
        'GammaCompilerPackages', 'SomeElectionCompilerModels', 'SomeElectionCompilerPackages',
        'SomeElectionCompilerSolutionRoot', 'InspectSomeElectionCompiler'],
        inspector='InspectSomeElectionCompiler', lines=1571, size=57699, targets=94,
        digest='cba82fbf1cd3716fcdcbecf556d8aa7a058cf26def6806c4ade3c4486e1e6ad5'),
}
scope = scopes[args.scope]
folder = root/args.scope
report = json.loads((folder/'COMPILATION.json').read_text(encoding='utf-8'))
audit = json.loads((folder/'STATEMENT_DEPENDENCIES.json').read_text(encoding='utf-8'))
build = json.loads((folder/'BUILD_REPORT.json').read_text(encoding='utf-8'))
measurement = json.loads((folder/'MEASUREMENT.json').read_text(encoding='utf-8'))
assert report['success'] is True and report['modules'] == scope['modules']
assert 'Lean (version 4.35.0-rc3,' in report['toolchain']
assert len(report['checks']) == len(scope['modules'])
for module, row in zip(scope['modules'], report['checks'], strict=True):
    source = root/(module+'.lean')
    assert row['module'] == module and row['exit_code'] == 0
    assert row['sha256'] == hashlib.sha256(source.read_bytes()).hexdigest()
    text = source.read_text(encoding='utf-8')
    assert text.startswith('module\n') and len(text.splitlines()) <= 10000
    assert not re.search(r'\b(sorry|admit|native_decide)\b', text)
limits = report['limits']
assert 0 < int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0' and 0 < int(limits['pids.max']) <= 64
assert 0 < int(report['memory_peak']) <= int(limits['memory.max'])
expected = set(re.findall(r'(?m)^\s+(ReducibleFlow\.[\w.]+),?\s*$',
    (root/(scope['inspector']+'.lean')).read_text(encoding='utf-8')))
assert audit['whole_paper_complete'] is False and audit['permitted_axioms_only'] is True
assert set(audit['roots']) == expected
assert {row['name'] for row in audit['root_axioms']} == expected
assert all(set(row['axioms']) <= {'propext', 'Quot.sound', 'Classical.choice'}
    for row in audit['root_axioms'])
assert (build['lines'], build['bytes'], build['sha256'], build['theorem_targets']) == \
    (scope['lines'], scope['size'], scope['digest'], scope['targets'])
assert (measurement['lines'], measurement['bytes'], measurement['challenge_sha256']) == \
    (scope['lines'], scope['size'], scope['digest'])
assert build['unconstrained_computational_definition_holes'] == 0
assert measurement['whole_paper_complete'] is False
assert measurement['independent_Challenge_compared'] is False
assert measurement['nanoda_replayed'] is False and measurement['size_compliant'] is False
for relative, digest in build['inputs'].items():
    source = root/relative
    if not source.is_file():
        source = root.parent.parent/relative
    assert source.is_file() and hashlib.sha256(source.read_bytes()).hexdigest() == digest, relative
assert hashlib.sha256((root/'build_nested_interface.py').read_bytes()).hexdigest() == \
    '0d64660a306841b1faa61982eaa46a5423d4e0d2d8a2789092247c30c904cd5c'
if args.scope == 'frame_population':
    for suffix in ['electionSPFixedProfileFrameListing', 'unrootedPartitionListing',
            'codeToSetoid', 'SetoidCode', 'relationListing', 'Histogram']:
        assert not any(suffix in name for name in build['declarations']), suffix
    for name in ['populationMarkedFrame', 'populationMarkedCount', 'PopulationFullUnpointedCounting']:
        assert 'ReducibleFlow.Statement.'+name in build['declarations'], name
else:
    for name in ['gammaCompilerStep', 'gammaCompiler', 'compiledSomePrimitive',
            'compiledSomeElectionFixed', 'compiledSomeElectionNumerator', 'CompiledSomeElectionSpecification']:
        assert 'ReducibleFlow.Statement.'+name in build['declarations'], name
    step = (root/'GammaCompilerModels.lean').read_text(encoding='utf-8').split('def gammaCompilerStep ', 1)[1]
    step = step.split('def gammaCompiler ', 1)[0]
    assert not any(name in step for name in ['gammaPhysicalCensus', 'gammaNumericCensus', 'Nat.card (GammaFixedGraph'])
result = dict(success=True, kind='source_bound_compilation_and_axiom_audit', scope=args.scope,
    current_source_hashes_and_full_root_axioms_checked=True,
    source_input_manifest_checked=True, unconstrained_computational_definition_holes=0,
    whole_paper_complete=False, independent_Challenge_compared=False,
    nanoda_replayed=False, clean_release_build=False, size_compliant=False,
    line_cap_satisfied=False, byte_cap_satisfied=True,
    lines=scope['lines'], bytes=scope['size'], theorem_targets=scope['targets'],
    modules=len(scope['modules']), memory_peak=int(report['memory_peak']))
text = json.dumps(result, indent=2)+'\n'
if args.output:
    args.output.write_text(text, encoding='utf-8')
print(text, end='')
