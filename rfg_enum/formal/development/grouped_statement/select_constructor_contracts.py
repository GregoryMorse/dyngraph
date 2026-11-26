"""Select concrete coordinate constructors with their exhaustive equations.

Does not change a Challenge body, remove a theorem target or create a hole.
Use only after mathematical review of the complete constructor contracts.
The official Comparator and independent kernels remain unchanged.
"""
from pathlib import Path
import argparse
import hashlib
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('profile', type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
directory = args.profile.resolve()
plan = json.loads((directory/'VERIFICATION_PLAN.json').read_text(encoding='utf-8'))
config_path = directory/'comparator.json'
config = json.loads(config_path.read_text(encoding='utf-8'))
build_path = directory/'BUILD_REPORT.json'
build = json.loads(build_path.read_text(encoding='utf-8'))
assert build['unconstrained_computational_definition_holes'] == 0
contracts = plan['constructor_contracts']
assert contracts and all(name.startswith('ReducibleFlow.Formal.') for name in contracts)
for name, equations in contracts.items():
    assert name in build['declarations'] and equations
    assert set(equations) <= set(config['theorem_names'])
assert not config['definition_names'] or config['definition_names'] == list(contracts)
config['definition_names'] = list(contracts)
build['concrete_constructor_contracts'] = contracts
build['inputs'][Path(__file__).name] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
config_path.write_text(json.dumps(config, indent=2)+'\n', encoding='utf-8')
build_path.write_text(json.dumps(build, indent=2)+'\n', encoding='utf-8')
print(json.dumps({'concrete_constructors': len(contracts), 'theorem_targets_unchanged': len(config['theorem_names'])}))
