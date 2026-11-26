"""Negative controls: a passing receipt must not hide stale or weakened evidence."""
from pathlib import Path
import argparse
import copy
import json
from validate_constructor_receipts import read_payload, validate

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', type=Path, required=True)
parser.add_argument('--profile', type=Path, required=True)
parser.add_argument('--output', type=Path)
args = parser.parse_args()
formal, directory = args.formal.resolve(), args.profile.resolve()
original = read_payload(directory)
validate(formal, directory, original)
mutations = {
    'missing constructor target': lambda p: p['config']['definition_names'].pop(),
    'empty constructor contract': lambda p: p['plan']['constructor_contracts'].update(
        {p['config']['definition_names'][0]: []}),
    'unselected constructor equation': lambda p: p['plan']['constructor_contracts'].update(
        {p['config']['definition_names'][0]: ['not_a_selected_equation']}),
    'false kernel success': lambda p: p['comparison'].update(success=False),
    'extra axiom': lambda p: p['config']['permitted_axioms'].append('sorryAx'),
    'whole-paper inflation': lambda p: p['build'].update(whole_paper_complete=True),
    'fake clean build': lambda p: p['comparison'].update(clean_release_build=True),
    'missing target': lambda p: p['config']['theorem_names'].pop(),
    'stale Challenge': lambda p: p['build'].update(sha256='0'*64),
    'wrong line count': lambda p: p['build'].update(lines=1),
    'computational hole': lambda p: p['build'].update(unconstrained_computational_definition_holes=1),
    'missing replay': lambda p: p.update(replay='Your solution is okay!'),
    'unlimited memory': lambda p: p['comparison']['limits'].update({'memory.max': 'max'}),
    'swap enabled': lambda p: p['data']['limits'].update({'memory.swap.max': 'max'}),
    'stale data audit': lambda p: p['data'].update(challenge_sha256='0'*64),
    'failed data check': lambda p: p['data']['audit'].update(no_computational_holes=False),
    'stale checked model': lambda p: p['comparison']['sources'].update(
        {p['plan']['source_modules'][0]+'.lean': '0'*64}),
    'path traversal': lambda p: p['build']['inputs'].update({'../outside': '0'*64}),
}
for name, mutate in mutations.items():
    candidate = copy.deepcopy(original)
    mutate(candidate)
    try:
        validate(formal, directory, candidate)
    except (AssertionError, KeyError, ValueError, OSError):
        continue
    raise AssertionError('Accepted invalid evidence: '+name)
result = json.dumps({'success': True, 'negative_controls': len(mutations)}, indent=2)+'\n'
if args.output:
    args.output.write_text(result, encoding='utf-8')
print(result, end='')
