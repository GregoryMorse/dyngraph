"""Passive turn history; the user revoked automatic review pauses on 2026-10-11."""
from datetime import datetime, timezone
from pathlib import Path
import json


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def write(path, value):
    temp = path.with_suffix('.tmp')
    temp.write_text(json.dumps(value, indent=2) + '\n', encoding='utf-8')
    temp.replace(path)


def after_capture(job, event):
    control = job / 'control'
    policy = control / 'round_budget_policy.json'
    if not policy.exists():
        return ''
    rules = read(policy)
    assert rules['session_id'] == event.get('session_id')
    turn = event.get('turn_id')
    assert isinstance(turn, str) and turn
    state_path = control / 'round_budget_state.json'
    state = read(state_path) if state_path.exists() else {
        'session_id':rules['session_id'], 'total_turns_used':0,
        'rounds':{}, 'counted_turn_ids':[], 'pause_requested':False}
    progress_path = job / 'repo/lnf/formal/ROUND_PROGRESS.json'
    progress = read(progress_path) if progress_path.exists() else {'current_round':'R01','rounds':{}}
    key = progress['current_round']
    assert key in {f'R{n:02}' for n in range(1,33)}, 'Unknown budget round'
    record = progress.get('rounds',{}).get(key,{})
    if turn not in state['counted_turn_ids']:
        state['counted_turn_ids'].append(turn)
        state['total_turns_used'] += 1
        state['rounds'][key] = state['rounds'].get(key,0) + 1
    used = state['rounds'].get(key,0)
    if state.get('pause_requested') and 'historical_review_pause' not in state:
        state['historical_review_pause'] = {
            'reason': state.get('pause_reason'), 'round': state.get('paused_round'),
            'policy_revoked_at_utc': rules.get('updated_at_utc')}
    state.update(current_round=key, updated_at_utc=datetime.now(timezone.utc).isoformat(),
                 turn_limit_per_round=None, total_turn_budget=None,
                 pause_requested=False, auto_pause_enabled=False,
                 workflow_mode='continuous_until_complete_or_user_pause',
                 closed_clauses=record.get('closed_clauses','See current PROGRESS.md'),
                 remaining_clauses=record.get('remaining_clauses','See current PROGRESS.md'))
    write(state_path,state)
    mirror = job / 'repo/.lnf-grind/round_budget.json'
    mirror.parent.mkdir(exist_ok=True)
    write(mirror,state)
    return (' Milestone '+key+': '+str(used)+' recorded turns. Turn limits and '
            'automatic review pauses are disabled by the user; continue substantive '
            'proof work toward complete paper gates.')
