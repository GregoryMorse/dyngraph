"""Preserve every existing main audit root while adding exact histogram bridges.

This creates separate capped inspectors; it never edits a frozen control inspector.
The sole main-root change is the proved whole-subject package renaming. All
other principal/support roots retain their original order and spelling.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PROOFS = [
    'PopulationKernelLaws', 'DenseHistogramTransferPackages', 'DenseHistogramContinuation',
    'DenseHistogramEscapePackages', 'DenseHistogramTerminalPackages', 'DenseHistogramRecordPackages',
    'DenseHistogramFuelPackages', 'DenseHistogramNativeLookup', 'DenseHistogramSpecificationPackages',
    'DenseStatisticsPackages',
]


def expected():
    source_path = ROOT/'InspectQuotientStatistics.lean'
    source = source_path.read_text(encoding='utf-8')
    assert source.count('import all QuotientStatisticsSolutionRoot') == 1
    assert source.count('ReducibleFlow.Statement.quotient_statistics_package,') == 1
    preamble = source.split('#audit_statement [', 1)[0].replace(
        'import all QuotientStatisticsSolutionRoot', 'import all DenseStatisticsSolutionRoot')
    blocks = re.findall(r'#audit_statement \[.*?\] to "[^"]+"', source, flags=re.S)
    assert len(blocks) == 2
    main = blocks[0].replace('ReducibleFlow.Statement.quotient_statistics_package,',
        'ReducibleFlow.Statement.dense_statistics_package,').replace(
        'quotient_statistics_statement_dependencies.json', 'dense_statistics_statement_dependencies.json')
    legacy = blocks[1].replace('quotient_statistics_equivalence_dependencies.json',
        'dense_statistics_legacy_equivalence_dependencies.json')
    inputs = {source_path.name: hashlib.sha256(source_path.read_bytes()).hexdigest(),
        Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    names = []
    for module in PROOFS:
        path = ROOT/(module+'.lean')
        text = path.read_text(encoding='utf-8')
        inputs[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
        names += ['ReducibleFlow.Statement.'+name for name in re.findall(r'(?m)^theorem (\w+)\b', text)]
    assert len(names) == len(set(names))
    histogram = '#audit_statement [\n'+',\n'.join('  '+name for name in names)
    histogram += '\n] to "dense_statistics_histogram_equivalence_dependencies.json"'
    lean = {
        'InspectDenseStatistics.lean': (preamble+main+'\n').encode('utf-8'),
        'InspectDenseStatisticsLegacy.lean': (preamble+legacy+'\n').encode('utf-8'),
        'InspectDenseHistogramEquivalence.lean': (preamble+histogram+'\n').encode('utf-8'),
    }
    manifest = dict(original_inspector='InspectQuotientStatistics.lean',
        generated_inspectors=list(lean), inputs=inputs,
        main_root_renaming={'ReducibleFlow.Statement.quotient_statistics_package':
            'ReducibleFlow.Statement.dense_statistics_package'},
        omitted_main_or_support_roots=[], new_histogram_equivalence_roots=names,
        generated_sha256={name: hashlib.sha256(value).hexdigest() for name, value in lean.items()},
        registry_entry_complete=False)
    return {**lean, 'DENSE_STATISTICS_AUDIT_INPUTS.json':
        (json.dumps(manifest, indent=2)+'\n').encode('utf-8')}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    outputs = expected()
    for name, value in outputs.items():
        path = ROOT/name
        if args.check:
            assert path.read_bytes() == value, name
        else:
            path.write_bytes(value)
    print(json.dumps({'generated_inspector_lines': {name: len(value.splitlines())
        for name, value in outputs.items() if name.endswith('.lean')},
        'omitted_main_or_support_roots': 0, 'registry_entry_complete': False}, indent=2))
