"""Print one closure card and record progress; no turn limits or automatic pauses."""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import json
import subprocess
import sys

FORMAL = Path(__file__).resolve().parent.parent
PLAN = FORMAL / 'ROUND_PLAN.json'
STATE = FORMAL / 'ROUND_PROGRESS.json'
COMPLETE = {'verified', 'evidence_checked'}


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def write(path, value):
    temp = path.with_suffix('.tmp')
    temp.write_text(json.dumps(value, indent=2) + '\n', encoding='utf-8')
    temp.replace(path)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=['check', 'show', 'status', 'next', 'begin', 'record', 'done'])
    p.add_argument('round', nargs='?')
    p.add_argument('--closed')
    p.add_argument('--remaining')
    p.add_argument('--proof-root', action='append', default=[])
    a = p.parse_args()
    plan = read(PLAN)
    cards = {r['id']: r for r in plan['rounds']}
    claims = {r['id']: r for r in read(FORMAL / 'claims.json')['claims']}
    assigned = [c for r in cards.values() for c in r['claim_ids']]
    original = set(assigned) | set(plan['coverage']['previously_complete_preserved'])
    assert len(assigned) == len(set(assigned)), 'Duplicate round owners'
    assert original == set(claims), 'Claim inventory changed: review assignment explicitly'
    assert len(cards) == plan['round_count'] == 32
    state = read(STATE) if STATE.exists() else {
        'schema_version': 1, 'current_round': 'R01', 'total_turns_used': 0,
        'review_budget_turns': plan['review_budget_turns'],
        'native_goal_lifecycle_changed': False,
        'rounds': {k: {'state': 'pending', 'turns_used': 0, 'history': []} for k in cards}}
    trusted = FORMAL.parent.parent / '.lnf-grind/round_budget.json'
    if trusted.exists():
        usage = read(trusted)
        state['total_turns_used'] = max(state['total_turns_used'], usage['total_turns_used'])
        for key, used in usage['rounds'].items():
            state['rounds'][key]['turns_used'] = max(state['rounds'][key]['turns_used'], used)
    state['review_budget_turns'] = None
    state['workflow_mode'] = 'continuous_until_complete_or_user_pause'
    def ready(card):
        return all(state['rounds'][k]['state'] == 'done' for k in card['depends_on'])
    def gate(card):
        # Gate detailed irreducible/delivery work on ORIGINAL inventory and the
        # actual trusted controller result, not this scheduling metadata.
        job = 'all' if card['number'] >= 31 else 'reducible'
        if card['number'] < 16:
            return
        r = subprocess.run([sys.executable, str(FORMAL / 'inventory.py'), '--check',
                            '--require-complete', job], capture_output=True, text=True)
        if r.returncode:
            raise SystemExit('Original ' + job + ' completion gate is not satisfied.')
        result = FORMAL.parent.parent / '.lnf-grind/result.json'
        assert result.is_file(), 'Trusted complete checkpoint required first'
        value = read(result)
        assert value.get('ok'), 'Trusted audit has not passed'
        flags = value['checkpoint']['paper_fully_verified']
        assert flags['red'] and (job != 'all' or flags['irred']), 'Trusted paper flags not complete'
    if a.action == 'check':
        print(json.dumps({'rounds': len(cards), 'review_turns': plan['review_budget_turns'],
                          'claims': len(claims), 'assigned_unfinished_baseline': len(assigned),
                          'previously_complete': len(original) - len(assigned),
                          'all_claims_covered_once': True}, indent=2))
        return
    if a.action == 'status':
        print(json.dumps({'current_round': state['current_round'],
                          'turns_used': state['total_turns_used'],
                          'review_budget': state['review_budget_turns'],
                          'rounds': {k: {x:v[x] for x in ['state','turns_used']} for k,v in state['rounds'].items()}}, indent=2))
        return
    if a.action == 'next':
        choices = [c for c in cards.values() if ready(c) and
                   state['rounds'][c['id']]['state'] != 'done']
        print(json.dumps(choices[0] if choices else {'state':'needs_review',
                         'reason':'No dependency-ready milestone remains. Identify the actual prerequisite; no turn limit applies.'}, indent=2))
        return
    key = a.round or state['current_round']
    assert key in cards, 'Unknown round'
    card, record = cards[key], state['rounds'][key]
    if a.action == 'show':
        print(json.dumps({**card, 'turns_used': record['turns_used'], 'state': record['state']}, indent=2))
        return
    stamp = datetime.now(timezone.utc).isoformat()
    if a.action == 'begin':
        assert ready(card), 'Complete the named round prerequisites first'
        gate(card)
        if record['state'] == 'done':
            raise SystemExit('Already completed: reuse it, do not rebuild it.')
        record['turns_used'] += 1
        record['state'] = 'in_progress'
        state['total_turns_used'] += 1
        state['current_round'] = key
        record['history'].append({'started_at_utc': stamp, 'turn': record['turns_used']})
        write(STATE, state)
        print(json.dumps({**card, 'this_turn': record['turns_used'],
                          'turn_limit': None, 'automatic_pause': False}, indent=2))
        return
    assert a.closed is not None and a.remaining is not None, 'Record actual closed and residual clauses'
    record['closed_clauses'] = a.closed
    record['remaining_clauses'] = a.remaining
    record['recorded_at_utc'] = stamp
    if a.action == 'done':
        pending = [c for c in card['claim_ids'] if claims[c]['status'] not in COMPLETE or
                   claims[c].get('statement_review') != 'exact' or not claims[c].get('proof_roots')]
        assert not pending, 'Whole owned scopes still incomplete: ' + ', '.join(pending)
        if key == 'R01':
            assert a.proof_root, 'Record the actual reviewed support proof roots'
            audit = (FORMAL / 'LNF/Audit.lean').read_text()
            assert all('#print axioms '+r in audit for r in a.proof_root), 'Register every reviewed focused-kernel support root; the controller audits it after capture'
        if key in {'R15','R30'}:
            job = 'reducible' if key == 'R15' else 'all'
            subprocess.run([sys.executable, str(FORMAL/'inventory.py'), '--check',
                            '--require-complete', job], check=True)
        record['state'] = 'done'
        record['support_roots'] = a.proof_root
        record['audit_note'] = 'Metadata consistent; only original Lean/controller/CI evidence establishes verified proof and paper closure.'
    else:
        record['state'] = 'in_progress'
    write(STATE, state)
    print(json.dumps({'round':key, 'state':record['state'], 'turns_used':record['turns_used'],
                      'closed':a.closed, 'remaining':a.remaining}, indent=2))


if __name__ == '__main__':
    main()
