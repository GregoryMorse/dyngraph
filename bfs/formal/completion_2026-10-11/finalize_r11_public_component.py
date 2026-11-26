"""Reconcile, checkpoint, record and check once under one guarded process.

The final ledger check reuses only the exact dependency validations already
computed in this invocation. No persisted validation cache or check is skipped.
"""
from pathlib import Path
import json
import runpy
import sys

H = Path(__file__).resolve().parent
ROOT = H.parents[2]
sys.path.insert(0, str(ROOT / 'bfs/formal'))
from resource_limits import require_memory_budget
require_memory_budget()
from validate_r11_public_component import validate

n = int(sys.argv[1])
recorder = (H / sys.argv[2]).resolve()
assert recorder.parent == H and recorder.name.startswith('record_r11_') and recorder.suffix == '.py'
value = validate(H, n)
receipt = H / f'R11_public_component_{n}/validation.json'
if receipt.exists():
    assert json.loads(receipt.read_text(encoding='utf-8')) == value
else:
    receipt.write_text(json.dumps(value, indent=2) + '\n', encoding='utf-8')


def execute(path, args):
    previous = sys.argv
    try:
        sys.argv = [str(path), *map(str, args)]
        runpy.run_path(str(path), run_name='__main__')
    finally:
        sys.argv = previous


execute(H / 'checkpoint_r11_public_component.py', [n])
handoff = json.loads((H / 'PLANNING_HANDOFF.json').read_text(encoding='utf-8'))
card = json.loads((ROOT / handoff['active_proof_card']).read_text(encoding='utf-8'))
lo, hi = card['attempt_range']
if n == hi:
    execute(H / 'review_r11_public_round.py', [lo, hi])
execute(recorder, [n])
hits = validate.cache_info().hits
execute(H / 'verify_plan.py', [])
assert validate.cache_info().hits > hits
print(json.dumps(dict(status='validated_checkpointed_recorded_and_ledger_checked', check=n,
    exact_lineage_reused_only_within_this_process=True, new_accepted_proof_credit=0, whole_paper_verified=False)))
