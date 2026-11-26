"""Reject stale or uncapped source receipts for a complete subject interface."""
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

def changed(receipt, mutate):
    def apply(directory):
        path = directory/receipt
        data = json.loads(path.read_text(encoding='utf-8'))
        mutate(data)
        path.write_text(json.dumps(data), encoding='utf-8')
    return apply

controls = {
    'failed source compile': changed('LABELED_COMPILATION.json', lambda d: d.update(success=False)),
    'wrong toolchain': changed('LABELED_COMPILATION.json', lambda d: d.update(toolchain='Lean 4.34.0')),
    'uncapped memory': changed('LABELED_COMPILATION.json', lambda d: d['limits'].update({'memory.max':'max'})),
    'swap enabled': changed('LABELED_COMPILATION.json', lambda d: d['limits'].update({'memory.swap.max':'4096'})),
    'stale latest source': changed('LABELED_COMPILATION.json', lambda d: d['checks'][0].update(sha256='0'*64)),
    'missing latest receipt': lambda directory: (directory/'LABELED_COMPILATION.json').unlink(),
}
for name, mutate in controls.items():
    with tempfile.TemporaryDirectory(prefix='enum-subject-receipt-') as directory:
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
result = {'success':True, 'source_receipt_negative_controls':len(controls)}
args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
print(json.dumps(result, indent=2))
