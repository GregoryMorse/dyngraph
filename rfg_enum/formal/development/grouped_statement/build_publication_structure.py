"""Prepare the approved eight-clause structural principal interface.

Use the current native audit. Restore only already-audited literal source
proof prerequisites; the original eleven-field reconstruction stays in the
separate complete support audit. Historical reports are not rewritten.
"""
from pathlib import Path
import hashlib
import json
import prepare_sigma_port_report as prerequisites
from validate_specification_boundary import audit

ROOT = Path(__file__).resolve().parent


def prepare():
    read = lambda path: json.loads(path.read_text(encoding='utf-8'))
    current = read(ROOT / 'PUBLICATION_STRUCTURE_DEPENDENCIES.json')
    previous = read(ROOT / 'registry_scope_evidence/STRUCTURE_PORT_DEPENDENCIES.json')
    sigma = read(ROOT / 'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json')
    audit(current)
    audit(previous)
    pool = {row['name']: row for row in previous['declarations']}
    restored = []
    rows = []
    for row in current['declarations']:
        if row['name'] in pool:
            old = pool[row['name']]
            assert row['source_module'] == old['source_module'] and row['kind'] == old['kind']
            assert set(row['dependencies']) <= set(old['dependencies']), row['name']
            restored.append(row['name'])
            row = old
        rows.append(row)
    main = dict(current, declarations=rows)
    # The frozen augmented source manifest supplies the unchanged already
    # audited prerequisites. Derivation is explicitly not a raw Lean report.
    result = prerequisites.augment(main, previous, [sigma])
    result['structural_author_scope'] = dict(
        raw_Lean_report=False,
        principal_roots_unchanged_from_current_native_audit=True,
        source_prerequisites_restored_from_previous_full_audit=restored,
        no_original_proofs_removed=True,
        inputs={name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in (
            'PUBLICATION_STRUCTURE_DEPENDENCIES.json', 'STRUCTURAL_SUPPORTING_SCOPE.json',
            'STRUCTURE_SCOPE_BUILD.json', 'registry_scope_evidence/STRUCTURE_PORT_DEPENDENCIES.json')})
    return result


if __name__ == '__main__':
    output = ROOT / 'structure_principal'
    output.mkdir(exist_ok=True)
    result = prepare()
    (output / 'PORT_DEPENDENCIES.json').write_bytes((json.dumps(result, indent=2) + '\n').encode())
    print('Prepared approved structural closure:', len(result['declarations']), 'declarations')
