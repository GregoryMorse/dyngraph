"""Corrupt a genuinely current source receipt, for any incremental profile.

The original rooted-subject test is retained unchanged. This variant chooses
the current non-inspector source row from the profile's explicit receipt plan.
"""
from pathlib import Path
import argparse
import json
import shutil
import tempfile
from validate_subject_interface import validate_compilation

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', required=True, type=Path)
parser.add_argument('--profile', required=True, type=Path)
parser.add_argument('--output', required=True, type=Path)
args = parser.parse_args()
formal, profile = args.formal.resolve(), args.profile.resolve()
validate_compilation(formal, profile)
plan = json.loads((profile/'VERIFICATION_PLAN.json').read_text(encoding='utf-8'))
current = {}
for filename in plan['source_compilation_receipts']:
    receipt = json.loads((profile/filename).read_text(encoding='utf-8'))
    for index, row in enumerate(receipt['checks']):
        old = current.get(row['module'])
        if old is None or old[0] < row['started']:
            current[row['module']] = (row['started'], filename, index)
module = next(name for name in sorted(current) if not name.startswith('Inspect'))
_, receipt_name, row_index = current[module]


def changed(mutate):
    def apply(directory):
        path = directory/receipt_name
        data = json.loads(path.read_text(encoding='utf-8'))
        mutate(data)
        path.write_text(json.dumps(data), encoding='utf-8')
    return apply


controls = {
    'failed source compile': changed(lambda d: d.update(success=False)),
    'wrong toolchain': changed(lambda d: d.update(toolchain='Lean 4.34.0')),
    'uncapped memory': changed(lambda d: d['limits'].update({'memory.max': 'max'})),
    'swap enabled': changed(lambda d: d['limits'].update({'memory.swap.max': '4096'})),
    'stale current source': changed(lambda d: d['checks'][row_index].update(sha256='0'*64)),
    'missing current receipt': lambda directory: (directory/receipt_name).unlink(),
}
for name, mutate in controls.items():
    with tempfile.TemporaryDirectory(prefix='enum-current-receipt-') as directory:
        copy = Path(directory)
        for source in profile.iterdir():
            if source.is_file():
                shutil.copyfile(source, copy/source.name)
        mutate(copy)
        try:
            validate_compilation(formal, copy)
        except (AssertionError, ValueError, OSError, KeyError):
            continue
        raise AssertionError('Accepted corrupt source evidence: '+name)
result = dict(success=True, source_receipt_negative_controls=len(controls),
    mutated_receipt=receipt_name, current_module=module, row_index=row_index)
args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
print(json.dumps(result, indent=2))
