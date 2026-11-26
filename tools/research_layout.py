"""Explicit moved-path lookup and byte provenance; never changes filesystem APIs.

Only joins made on LayoutPath use the recorded relocation. Proof files and
historical receipt identifiers are not rewritten. Ordinary Path remains ordinary.
"""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / 'tools/layout/organization_20261111.json'


@lru_cache(maxsize=1)
def records():
    current = json.loads(RECORD.read_text(encoding='utf-8')) if RECORD.is_file() else {'moves': [], 'directory_moves': []}
    direct = {row['old']: row['new'] for row in current['moves']}
    old = direct.get('dom/RELOCATION_20261111.json', 'dom/RELOCATION_20261111.json')
    path = ROOT / old
    previous = json.loads(path.read_text(encoding='utf-8')) if path.is_file() else {'moves': []}
    return previous, current


@lru_cache(maxsize=1)
def tables():
    previous, current = records()
    return ({row['old']: row['new'] for record in (previous, current) for row in record['moves']},
            sorted(current.get('directory_moves', []), key=lambda row: -len(row['old'])))


def resolve_path(path):
    path = Path(path).absolute()
    try:
        relative = path.relative_to(ROOT).as_posix()
    except ValueError:
        return path
    direct, folders = tables()
    for _ in range(4):
        changed = direct.get(relative)
        if changed is None:
            for row in folders:
                if relative == row['old'] or relative.startswith(row['old'] + '/'):
                    changed = row['new'] + relative[len(row['old']):]
                    break
        if changed is None or changed == relative:
            # New verification reports should not recreate the old root clutter.
            if relative.startswith('lnf/formal/') and relative.count('/') == 2:
                name = relative.rsplit('/', 1)[1]
                if name.endswith('.json') and name not in {'claims.json', 'ROUND_STATE.json', 'ROUND_PLAN.json', 'lake-manifest.json'}:
                    relative = 'lnf/formal/verify/reports/' + name
                elif name.startswith('source_') and name.endswith('.py'):
                    relative = 'lnf/formal/verify/' + name
            elif relative.startswith('dom/dom_') and relative.count('/') == 1 and relative.endswith('.json'):
                relative = 'dom/verify/' + relative.split('/', 1)[1]
            return ROOT / relative
        relative = changed
    raise ValueError('Cyclic relocation: ' + str(path))


class LayoutPath(type(Path())):
    """A project root whose / operator resolves only documented moved paths."""
    def __truediv__(self, child):
        return type(self)(resolve_path(Path(str(self)) / child))


def source_matches_receipt(path, expected):
    path = resolve_path(path)
    current = path.read_bytes()
    target = path.relative_to(ROOT).as_posix()
    pending = [current]
    seen = set()
    while pending:
        raw = pending.pop()
        digest = sha256(raw).hexdigest()
        if digest == expected:
            return True
        if digest in seen:
            continue
        seen.add(digest)
        for record in records():
            for row in record['moves']:
                if (row.get('archive_member') and row['after_sha256'] == digest
                        and resolve_path(ROOT / row['new']).relative_to(ROOT).as_posix() == target):
                    archive = resolve_path(ROOT / record['source_archive'])
                    if sha256(archive.read_bytes()).hexdigest() != record['source_archive_sha256']:
                        raise ValueError('Changed provenance archive: ' + str(archive))
                    with zipfile.ZipFile(archive) as saved:
                        before = saved.read(row['archive_member'])
                    if sha256(before).hexdigest() != row['before_sha256']:
                        raise ValueError('Changed source preimage: ' + row['old'])
                    pending.append(before)
    return False
