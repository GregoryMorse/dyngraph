"""Local round tracker for the LNF formalization (see ROUND_PLAN.md).

Usage (from lnf/formal):
    python tools/round_state.py next              # print the card to work on (activates it)
    python tools/round_state.py status            # one line per round + coverage check
    python tools/round_state.py done L03 "note"   # close the round (no review gate)
    python tools/round_state.py park L03 "why + next idea"   # skip it for now
    python tools/round_state.py row irred:prop:worst [more ids]  # paper text + ledger notes

There is no approval, review or turn-budget gate: `done` and `park` always
succeed.  A round parked once is offered again once in the second pass; parked
again it is closed as `parked-final`.  When no round is todo/active/parked-once
`next` and `status` print the line ALL ROUNDS CLOSED.
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import sys as _s; _s.stdout.reconfigure(encoding="utf-8")
import datetime
import json
import re
import sys
from pathlib import Path

from lnf_formal_layout import formal_root
HERE = formal_root()
STATE = HERE / 'ROUND_STATE.json'
PLAN = HERE / 'ROUND_PLAN.md'
CLOSED = {'done', 'parked-final'}


def load():
    return json.loads(STATE.read_text(encoding='utf-8'))


def save(s):
    STATE.write_text(json.dumps(s, indent=2) + '\n', encoding='utf-8', newline='\n')


def card(rid: str) -> str:
    text = PLAN.read_text(encoding='utf-8')
    m = re.search(r'^### ' + re.escape(rid) + r'\b.*?(?=^### |\Z)', text, re.M | re.S)
    return m.group(0).rstrip() if m else f'(no card {rid} in ROUND_PLAN.md)'


def walk(o):
    if isinstance(o, dict):
        if 'id' in o and 'status' in o:
            yield o
        for v in o.values():
            yield from walk(v)
    elif isinstance(o, list):
        for v in o:
            yield from walk(v)


def coverage(s) -> list[str]:
    claims = json.loads((HERE / 'claims.json').read_bytes().decode('utf-8'))
    owned = {r for rd in s['rounds'] for r in rd.get('rows', [])}
    return [c['id'] for c in walk(claims) if c['status'] != 'verified' and c['id'] not in owned]


def pick(s):
    for rd in s['rounds']:
        if rd['status'] == 'active':
            return rd
    for rd in s['rounds']:
        if rd['status'] == 'todo' and not rd.get('final'):
            return rd
    for rd in s['rounds']:
        if rd['status'] == 'parked':
            return rd
    for rd in s['rounds']:
        if rd['status'] == 'todo':
            return rd
    return None


def main() -> int:
    s = load()
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'status'
    today = datetime.date.today().isoformat()
    if cmd == 'next':
        rd = pick(s)
        if rd is None:
            print('ALL ROUNDS CLOSED')
            return 0
        if rd['status'] == 'parked':
            rd['second_pass'] = True
            print('SECOND PASS: one focused attempt on the parked reason below, then `done` or `park` (final).')
            print('Parked because:', rd.get('note', ''))
        rd['status'] = 'active'
        rd.setdefault('started', today)
        save(s)
        print(card(rd['id']))
        print('\nRows owned:', ', '.join(rd.get('rows', [])) or '(none)')
        return 0
    if cmd == 'row':
        sys.stdout.reconfigure(encoding='utf-8')
        claims = json.loads((HERE / 'claims.json').read_bytes().decode('utf-8'))
        for c in walk(claims):
            if c['id'] in sys.argv[2:]:
                print(f"== {c['id']} [{c['status']}] review={c.get('statement_review')} "
                      f"planned={c.get('planned_declaration')} deps={c.get('depends_on')}")
                print('-- paper source:\n' + c.get('source_text', ''))
                print('-- remaining:\n' + c.get('remaining', ''))
                print('-- proof_roots:', len(c.get('proof_roots', [])))
        return 0
    if cmd in ('done', 'park'):
        rid, note = sys.argv[2], ' '.join(sys.argv[3:])
        rd = next((r for r in s['rounds'] if r['id'] == rid), None)
        if rd is None:
            print('unknown round', rid)
            return 2
        if cmd == 'done':
            rd['status'] = 'done'
        else:
            rd['status'] = 'parked-final' if rd.get('second_pass') else 'parked'
        rd['note'] = note
        rd['closed' if cmd == 'done' else 'parked_on'] = today
        save(s)
        print(rid, '->', rd['status'])
        nxt = pick(s)
        print('next:', nxt['id'] if nxt else 'ALL ROUNDS CLOSED')
        return 0
    # status
    for rd in s['rounds']:
        print(f"{rd['id']:4s} {rd['status']:12s} {rd['title']}" + (f"  -- {rd['note']}" if rd.get('note') else ''))
    miss = coverage(s)
    if miss:
        print('UNOWNED non-verified rows (add them to a round in ROUND_STATE.json):', ', '.join(miss))
    if all(rd['status'] in CLOSED for rd in s['rounds']):
        print('ALL ROUNDS CLOSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())
