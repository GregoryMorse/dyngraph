"""Fail closed until the approved principal/support scope is fully accounted for.

This is coverage bookkeeping, not a replacement for Comparator or a semantic
review. A green single-theorem control must never imply whole-paper readiness.
"""
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
if (root/'palomar/ACTIVE_RELEASE.json').is_file():
    # A selected referee repair is checked against its own fresh reports;
    # historical profiles/receipts are not silently relabeled as current.
    sys.path.insert(0,str(root.parent.parent))
    from rfg_enum.validate_referee_release import validate
    print(json.dumps(validate(),indent=2))
    sys.exit(0)
inventory = json.loads((root/'evidence/STATEMENT_INVENTORY.json').read_text(encoding='utf-8'))
coverage = json.loads((root/'INTERFACE_COVERAGE.json').read_text(encoding='utf-8'))
if coverage.get('schema_version') == 2:
    # The author explicitly approved principal packages plus fully verified
    # supporting groups. This is not the older requirement that every helper
    # be a separate registry target. Do not infer coverage from row count alone.
    sys.path.insert(0, str(root/'scripts'))
    from validate_linked_release import validate
    print(json.dumps(validate(), indent=2))
    sys.exit(0)
config = json.loads((root/'comparator.json').read_text(encoding='utf-8'))
assert {row['id'] for row in inventory} == {row['id'] for row in coverage['rows']}
assert len(inventory) == len(coverage['rows']) == 74
selected = set(config['theorem_names'])
pending = [row['id'] for row in coverage['rows']
           if row['status'] != 'independently_exposed_and_reviewed'
           or not row['compared_declarations']
           or not set(row['compared_declarations']) <= selected]
if pending:
    print(json.dumps({'whole_paper_interface_complete': False,
                      'pending_original_obligations': pending,
                      'warning': 'The baseline Lean ledger is closed; these are distinct Palomar packaging/fidelity obligations.'}, indent=2))
    sys.exit(2)
print(json.dumps({'whole_paper_interface_complete': True, 'rows': 74,
                  'authoritative_comparator_still_required': True}))
