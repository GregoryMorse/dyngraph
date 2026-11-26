"""Validate a full subject's exact interface and all incremental source receipts.

Raw compilation receipts are never rewritten. The newest successful row for
each module is used, whether it came from a full or inspector-only check.
This does not promote a component to a complete registry entry or clean CI.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
from validate_independent_receipts import validate


def validate_compilation(formal, profile):
    result = validate(formal, profile)
    root = Path(__file__).resolve().parent
    plan = json.loads((profile/'VERIFICATION_PLAN.json').read_text())
    current, peaks = {}, []
    files = plan['source_compilation_receipts']
    assert len(files) >= 2 and len(files) == len(set(files))
    assert files[-1] == 'AUDIT_COMPILATION.json'
    assert all(re.fullmatch(r'[A-Z_]+\.json', name) for name in files)
    for name in files:
        receipt = json.loads((profile/name).read_text())
        assert receipt['success'] is True
        assert receipt['toolchain'].startswith('Lean (version 4.35.0-rc3,')
        assert [row['module'] for row in receipt['checks']] == receipt['modules']
        assert all(row['exit_code'] == 0 for row in receipt['checks'])
        limits = receipt['limits']
        assert 0 < int(limits['memory.max']) <= 8*1024**3
        assert limits['memory.swap.max'] == '0'
        assert 0 < int(limits['pids.max']) <= 64
        peaks.append(int(receipt['memory_peak']))
        for row in receipt['checks']:
            previous = current.get(row['module'])
            if previous is None or row['started'] > previous['started']:
                current[row['module']] = row
    expected = set(plan['source_modules']) - {'StatementDependencyAudit'}
    assert set(current) == expected
    last = json.loads((profile/'AUDIT_COMPILATION.json').read_text())['modules']
    assert len(last) == 1 and last[0].startswith('Inspect')
    for module, row in current.items():
        source = root/(module+'.lean')
        assert hashlib.sha256(source.read_bytes()).hexdigest() == row['sha256'], module
    return {**result, 'current_authored_modules': sorted(current),
        'incremental_compilation_receipts': files, 'compilation_memory_peak_bytes': max(peaks),
        'registry_entry_complete': False, 'release_root_migrated': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal', type=Path, required=True)
    parser.add_argument('--profile', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = json.dumps(validate_compilation(args.formal.resolve(), args.profile.resolve()), indent=2)+'\n'
    if args.output:
        args.output.write_text(result, encoding='utf-8')
    print(result, end='')
