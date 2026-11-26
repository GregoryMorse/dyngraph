"""Check full row preservation in the linked subject plan, not proof completion."""
from pathlib import Path
import argparse
import hashlib
import json


def subject_crosswalk(formal, plan_path):
    claims_path = formal / 'PRINCIPAL_CLAIMS.json'
    proofs_path = formal / 'proof_map.json'
    claims = json.loads(claims_path.read_text(encoding='utf-8'))
    proofs = json.loads(proofs_path.read_text(encoding='utf-8'))
    plan = json.loads(plan_path.read_text(encoding='utf-8'))
    entries = {entry['id']: entry for entry in plan['entries']}
    assert 1 <= len(entries) == len(plan['entries']) <= 3
    families = {family['family']: family for family in claims['families']}
    assert len(families) == claims['principal_result_families']
    assigned_families = {}
    for identity, entry in entries.items():
        for family in entry['default_families']:
            assert family in families and family not in assigned_families, family
            assigned_families[family] = identity
    assert set(assigned_families) == set(families)
    rows = {}
    for name, family in families.items():
        for row in family['original_statement_ids']:
            assert row not in rows and row in proofs, row
            assert proofs[row]['status'] == 'closed', row
            identity = plan['row_overrides'].get(row, assigned_families[name])
            assert identity in entries, identity
            rows[row] = {'family': name, 'entry': identity,
                'supporting_Lean_obligation': 'closed',
                'final_entry_exposure': 'requires_exact_complete_entry_verification'}
    assert set(rows) == set(proofs)
    assert len(rows) == claims['baseline_Lean_obligations_closed'] == 74
    assert set(plan['row_overrides']) <= set(rows)
    return {'row_partition_complete': True, 'rows_preserved': len(rows),
        'entries': [{'id': identity, 'title': entry['title'],
            'assigned_rows': sorted(row for row, value in rows.items() if value['entry'] == identity)}
            for identity, entry in entries.items()],
        'rows': rows,
        'inputs': {str(path.relative_to(formal)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in (claims_path, proofs_path, plan_path)},
        'all_final_entries_verified': False, 'whole_paper_interface_complete': False,
        'release_root_migrated': False,
        'warning': 'A complete scope partition is not proof that any final entry fits or verifies.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal', required=True, type=Path)
    parser.add_argument('--plan', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    result = subject_crosswalk(args.formal.resolve(), args.plan.resolve())
    args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({key: result[key] for key in ('row_partition_complete', 'rows_preserved',
        'all_final_entries_verified')}, indent=2))
