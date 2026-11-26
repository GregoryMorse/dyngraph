"""A larger file guard must not permit an unpinned runner or kernel."""
from pathlib import Path
import argparse
import copy
import json
from validate_independent_receipts import read_payload, validate

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', type=Path, required=True)
parser.add_argument('--profile', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
formal, profile = args.formal.resolve(), args.profile.resolve()
original = read_payload(profile)
validate(formal, profile, original)
assert original['plan']['verification_runner'] == 'verify_independent_interface_large_export.py'
controls = {
    'wrong runner bytes': lambda p: p['comparison'].update(verifier_sha256='0'*64),
    'unapproved runner': lambda p: p['plan'].update(verification_runner='unlimited_verifier.py'),
    'unlimited export claim': lambda p: p['comparison'].update(export_file_cap_bytes='max'),
    'different export bound': lambda p: p['comparison'].update(export_file_cap_bytes=1024**3),
    'wrong NanoDa bytes': lambda p: p['comparison'].update(nanoda_sha256='0'*64),
    'wrong official CLI bytes': lambda p: p['comparison'].update(cli_source_sha256='0'*64),
}
for name, mutate in controls.items():
    candidate = copy.deepcopy(original)
    mutate(candidate)
    try:
        validate(formal, profile, candidate)
    except (AssertionError, KeyError, ValueError, OSError):
        continue
    raise AssertionError('Accepted corrupt versioned verification: '+name)
result = dict(success=True, versioned_runner_negative_controls=len(controls))
args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
print(json.dumps(result, indent=2))
