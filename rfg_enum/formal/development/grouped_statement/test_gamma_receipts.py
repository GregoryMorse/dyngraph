"""Reject stale or weakened Gamma evidence without changing proof sources."""
from pathlib import Path
import argparse
import copy
import hashlib
import json
from validate_gamma_receipts import read_payload, validate

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', type=Path, required=True)
parser.add_argument('--report', type=Path, required=True)
args = parser.parse_args()
base = read_payload()
positive = validate(args.formal.resolve(), base)
mutations = {
    'whole_paper_overclaim': lambda p: p['build'].update(whole_paper_complete=True),
    'stale_source': lambda p: p['build'].update(sha256='0'*64),
    'failed_comparison': lambda p: p['comparison'].update(success=False),
    'failed_compiler': lambda p: p['comparison']['commands'][0].update(exit_code=1),
    'free_computational_hole': lambda p: p['config'].update(definition_names=['unconstrainedCount']),
    'omitted_unit_count': lambda p: p['config']['theorem_names'].remove('ReducibleFlow.Statement.gamma_unit_census'),
    'omitted_auxiliary': lambda p: p['build']['proposition_only_compiler_auxiliaries'].pop(),
    'extra_axiom': lambda p: p['audit']['root_axioms'][0]['axioms'].append('sorryAx'),
    'missing_independent_kernel': lambda p: p['comparison']['protected_comparator'].update(external_kernels={}),
    'unbounded_memory': lambda p: p['comparison']['limits'].update({'memory.max': 'max'}),
    'missing_kernel_verdict': lambda p: p.update(replay=''),
}
passed = []
for name, mutate in mutations.items():
    candidate = copy.deepcopy(base)
    mutate(candidate)
    try:
        validate(args.formal.resolve(), candidate)
    except (AssertionError, ValueError):
        passed.append(name)
    else:
        raise AssertionError('Invalid evidence accepted: '+name)
report = dict(success=True, positive=positive, negative_controls=passed,
    test_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    validator_sha256=hashlib.sha256(Path(__file__).with_name('validate_gamma_receipts.py').read_bytes()).hexdigest())
args.report.write_bytes((json.dumps(report, indent=2)+'\n').encode())
print(json.dumps(report, indent=2))
