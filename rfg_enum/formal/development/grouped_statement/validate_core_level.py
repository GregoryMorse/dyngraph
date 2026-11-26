"""Bind the independent core/level receipt and incremental compilation evidence.

The original six-module receipt is retained unchanged. Its inspector was
subsequently extended with explicit proof-only source contracts, so the newer
one-module receipt supersedes that inspector row only. Neither receipt is
silently rewritten, and neither makes this a clean all-principal release.
"""
from pathlib import Path
import argparse
import hashlib
import json

from validate_independent_receipts import validate


def validate_sources(formal, directory):
    result = validate(formal, directory)
    root = directory.parent
    current = {}
    peaks = []
    receipts = ['COMPILATION.json', 'AUDIT_COMPILATION.json']
    for filename in receipts:
        receipt = json.loads((directory/filename).read_text(encoding='utf-8'))
        assert receipt['success'] is True
        assert receipt['toolchain'].startswith('Lean (version 4.35.0-rc3,')
        limits = receipt['limits']
        assert 0 < int(limits['memory.max']) <= 8*1024**3
        assert limits['memory.swap.max'] == '0'
        assert 0 < int(limits['pids.max']) <= 64
        assert [row['module'] for row in receipt['checks']] == receipt['modules']
        assert all(row['exit_code'] == 0 for row in receipt['checks'])
        current.update({row['module']: row for row in receipt['checks']})
        peaks.append(int(receipt['memory_peak']))
    expected = {'CoreCountingModels', 'CoreCountingPackages', 'LevelConjunctionModels',
        'LevelConjunctionPackages', 'CoreLevelSolutionRoot', 'InspectCoreLevel'}
    assert set(current) == expected
    for module, row in current.items():
        assert hashlib.sha256((root/(module+'.lean')).read_bytes()).hexdigest() == row['sha256'], module
    assert json.loads((directory/'AUDIT_COMPILATION.json').read_text())['modules'] == ['InspectCoreLevel']
    audit = json.loads((directory/'STATEMENT_DEPENDENCIES.json').read_text())
    assert {'ReducibleFlow.Statement.core_counting_package',
        'ReducibleFlow.Statement.level_conjunction_package'} <= set(audit['roots'])
    build = json.loads((directory/'BUILD_REPORT.json').read_text())
    assert 'build_mathematical_interface.py' in build['inputs']
    return {**result, 'current_authored_modules': sorted(current),
        'incremental_compilation_receipts': receipts, 'compilation_memory_peak_bytes': max(peaks),
        'original_rows_exposed': ['cert:core', 'cert:levelconj', 'cor:bretbase'],
        'registry_entry_complete': False, 'release_root_migrated': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    formal = args.formal.resolve()
    directory = Path(__file__).resolve().parent/'core_level'
    result = json.dumps(validate_sources(formal, directory), indent=2)+'\n'
    if args.output:
        args.output.write_text(result, encoding='utf-8')
    print(result, end='')
