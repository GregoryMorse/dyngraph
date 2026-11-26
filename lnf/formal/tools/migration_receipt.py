"""Migration receipt of the LNF module-system migration (MODULE_MIGRATION_PLAN.md, M6 evidence 5).

Usage (from lnf/formal):

    python tools/migration_receipt.py --plan verify/reviews/migration/plan.json \
        --out verify/reviews/migration/MIGRATION_RECEIPT.json [--evidence NAME=PATH ...] [--check]

``--check`` without ``--evidence`` rechecks the evidence files the saved receipt records.

Read-only with respect to the Lean sources.  For every module of the plan it

* re-renders the module from the LEGACY bytes of the plan's baseline commit
  (``git cat-file``) with ``tools/module_migrate.render`` and requires the working
  tree file to be byte-identical (the migrated tree is exactly the reviewed plan);
* checks independently of the renderer that the body is the legacy body line for
  line, except for ``@[expose]`` / ``@[no_expose]`` attributes on the plan's lines,
  and that the header keeps every legacy import (with its kind) and leading comment;
* records the legacy and migrated SHA-256, physical lines, migration batch, import
  kinds, explicit imports added for transitive uses, section form, and the exposed /
  no_expose definitions;

and it records the SHA-256 of each ``--evidence`` file (fingerprint comparison, axiom
log comparisons, build status, verification route reports).  ``--check`` recomputes
the receipt and fails if it differs from ``--out`` in anything but the timestamp.
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import argparse
import hashlib
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

from lnf_formal_layout import formal_root

HERE = formal_root()
sys.path.insert(0, str(HERE / 'tools'))
from module_migrate import IMPORT, header_end, module_path, render  # noqa: E402
from module_tighten import legacy_sources  # noqa: E402

SCHEMA = 'lnf_module_migration_receipt_v1'
ATTR_ONLY = re.compile(r'@\[(?:expose|no_expose)\] ')
ATTR_FIRST = re.compile(r'@\[(?:expose|no_expose), ')
ATTR_LAST = re.compile(r', (?:expose|no_expose)\]')


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_attrs(line: str) -> str:
    return ATTR_LAST.sub(']', ATTR_FIRST.sub('@[', ATTR_ONLY.sub('', line, count=1), count=1), count=1)


def body_check(legacy: bytes, migrated: bytes, row: dict) -> list[str]:
    """Renderer-independent comparison; returns the problems found."""
    problems = []
    lt, mt = legacy.decode('utf-8'), migrated.decode('utf-8')
    nl = '\r\n' if '\r\n' in lt else '\n'
    if ('\r\n' in mt) != (nl == '\r\n'):
        problems.append('line ending style changed')
    ll, ml = lt.split(nl), mt.split(nl)
    end = header_end(ll)
    if ml[:2] != ['module', '']:
        problems.append('missing module header')
    section_lines = {'@[expose] public section', 'public section'}
    if row.get('section') == 'none':
        body_start = len(ml) - (len(ll) - end)
    else:
        try:
            body_start = next(i for i, x in enumerate(ml) if x in section_lines) + 1
        except StopIteration:
            return problems + ['no public section line']
    head = ml[2:body_start - (0 if row.get('section') == 'none' else 2)]
    legacy_imports = {}
    for x in ll[:end]:
        m = IMPORT.match(x.strip())
        if m:
            for mod in m.group(3).split():
                legacy_imports[mod] = True
    new_imports = {}
    for x in head:
        m = IMPORT.match(x.strip())
        if m:
            for mod in m.group(3).split():
                new_imports[mod] = ('public' if m.group(1) == 'public' else 'private') + (' all' if m.group(2) else '')
    lost = sorted(set(legacy_imports) - set(new_imports))
    if lost:
        problems.append('legacy imports removed: ' + ', '.join(lost))
    comments = [x for x in ll[:end] if x.strip() and not IMPORT.match(x.strip())]
    if comments != [x for x in head if x.strip() and not IMPORT.match(x.strip())]:
        problems.append('leading comments changed')
    body, lbody = ml[body_start:], ll[end:]
    if len(body) != len(lbody):
        return problems + [f'body has {len(body)} lines, legacy {len(lbody)}']
    # A plan attribute sits on the definition's keyword line or is merged into the attribute
    # block on the line just above it.
    attr_lines = {int(k) - 1 - end for k in row.get('attrs', {})}
    changed = set()
    for i, (a, b) in enumerate(zip(lbody, body)):
        if a == b:
            continue
        changed.add(i)
        if (i in attr_lines or i + 1 in attr_lines) and strip_attrs(b) == a:
            continue
        problems.append(f'body line {i + end + 1} differs beyond a visibility attribute')
        break
    if any(i not in changed and i - 1 not in changed for i in attr_lines):
        problems.append('a planned attribute is missing')
    if len(changed) != len(attr_lines):
        problems.append('attribute count differs from the plan')
    return problems


def build(a) -> dict:
    plan = json.loads(Path(a.plan).read_text(encoding='utf-8'))
    rev = plan['baseline_rev']
    names = sorted(plan['modules'])
    legacy = legacy_sources(names, rev)
    batches = json.loads(Path(a.batches).read_text(encoding='utf-8')) if a.batches else {}
    batch_of = {m: b for b, ms in batches.items() if b.startswith('M') for m in ms}
    rows, problems = {}, {}
    for name in names:
        row = plan['modules'][name]
        path = module_path(HERE, name)
        data = path.read_bytes()
        expected = render(legacy[name], row)
        issues = []
        if data != expected:
            issues.append('working tree differs from the plan rendering')
        issues += body_check(legacy[name], data, row)
        if len(data.splitlines()) > 9000:
            issues.append('over 9,000 lines')
        if issues:
            problems[name] = issues
        attrs = row.get('attrs', {})
        rows[name] = {
            'path': path.relative_to(HERE).as_posix(),
            'batch': batch_of.get(name),
            'legacy_sha256': sha(legacy[name]), 'migrated_sha256': sha(data),
            'legacy_lines': len(legacy[name].splitlines()), 'migrated_lines': len(data.splitlines()),
            'section': {'expose': '@[expose] public section', 'plain': 'public section',
                        'none': 'no section'}[row.get('section', 'expose')],
            'imports': row.get('imports', {}),
            'added_imports': row.get('added_imports', {}),
            'extra_import_lines': row.get('extra_imports', []),
            'exposed_definitions': sorted(row['names'][k] for k, v in attrs.items() if 'expose' in v),
            'no_expose_definitions': sorted(row['names'][k] for k, v in attrs.items() if 'no_expose' in v),
        }
    on_disk = {'.'.join(p.relative_to(HERE).with_suffix('').parts)
               for p in [HERE / 'LNF.lean'] + sorted((HERE / 'LNF').rglob('*.lean'))}
    unplanned = sorted(on_disk - set(names))
    legacy_left = sorted(n for n in on_disk if not module_path(HERE, n).read_bytes().startswith(b'module'))
    evidence = {}
    for item in a.evidence or []:
        key, _, p = item.partition('=')
        evidence[key] = {'path': Path(p).resolve().relative_to(HERE).as_posix(), 'sha256': sha(Path(p).read_bytes())}
    totals = {
        'modules': len(rows), 'unplanned_lnf_sources': unplanned, 'legacy_headers_left': legacy_left,
        'problems': problems,
        'imports': sum(len(r['imports']) for r in rows.values()),
        'plain_imports': sum(v == 'private' for r in rows.values() for v in r['imports'].values()),
        'added_imports': sum(len(r['added_imports']) for r in rows.values()),
        'blanket_exposed_modules': sorted(n for n, r in rows.items() if r['section'].startswith('@[expose]')),
        'exposed_definitions': sum(len(r['exposed_definitions']) for r in rows.values()),
        'no_expose_definitions': sum(len(r['no_expose_definitions']) for r in rows.values()),
        'max_migrated_lines': max(r['migrated_lines'] for r in rows.values()),
        'by_batch': {b: sum(r['batch'] == b for r in rows.values()) for b in sorted(set(batch_of.values()))},
    }
    return {
        'schema': SCHEMA, 'created_utc': datetime.now(timezone.utc).isoformat(),
        'baseline_rev': rev, 'plan': {'path': Path(a.plan).resolve().relative_to(HERE).as_posix(),
                                      'sha256': sha(Path(a.plan).read_bytes())},
        'ok': not problems and not unplanned and not legacy_left,
        'totals': totals, 'evidence': evidence, 'modules': rows,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--plan', required=True)
    ap.add_argument('--batches')
    ap.add_argument('--out', required=True)
    ap.add_argument('--evidence', nargs='*')
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    if a.check and a.evidence is None:
        # Recheck the evidence files recorded in the saved receipt (paths relative to lnf/formal).
        saved = json.loads(Path(a.out).read_text(encoding='utf-8'))['evidence']
        a.evidence = [f"{k}={HERE / v['path']}" for k, v in saved.items()]
    receipt = build(a)
    if a.check:
        old = json.loads(Path(a.out).read_text(encoding='utf-8'))
        old.pop('created_utc', None)
        new = dict(receipt)
        new.pop('created_utc')
        same = old == new
        print('receipt matches' if same else 'RECEIPT DIFFERS', '| ok =', receipt['ok'])
        return 0 if same and receipt['ok'] else 1
    Path(a.out).write_text(json.dumps(receipt, indent=1, ensure_ascii=False) + '\n', encoding='utf-8', newline='\n')
    print(json.dumps({k: v for k, v in receipt['totals'].items() if k != 'blanket_exposed_modules'}, indent=1))
    print('ok =', receipt['ok'])
    return 0 if receipt['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())
