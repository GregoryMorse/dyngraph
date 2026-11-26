"""Header rewriting for the LNF module-system migration (MODULE_MIGRATION_PLAN.md).

Usage (from lnf/formal):

    python tools/module_migrate.py conservative [--root DIR] [MODULE ...]
    python tools/module_migrate.py render PLAN.json [--root DIR] [--only MODULE ...]

``conservative`` rewrites legacy files to the plan's permissive first form,
without touching any declaration, statement or proof text:

    module

    public import A
    public import B

    @[expose] public section

    <the unchanged body>

``render`` regenerates module files from the LEGACY bytes of the baseline commit
under a plan (``tools/module_tighten.py``: per module, the kind of each import,
extra imports, whether the public section carries a blanket ``@[expose]``, and the
legacy lines whose definitions get ``@[expose]`` / ``@[no_expose]``).  It only
writes the header and attribute prefixes; every other byte is the legacy file's.

Line endings and the leading comments of every file are preserved.  ``--root``
points at another copy of ``lnf/formal`` (for server work trees).
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import argparse
import json
import re
import sys
from pathlib import Path

from lnf_formal_layout import formal_root

HERE = formal_root()
IMPORT = re.compile(r'^(?:(public|meta)\s+)?import\s+(all\s+)?(.+?)\s*$')
SECTION = '@[expose] public section'
PLAIN_SECTION = 'public section'


def module_path(root: Path, name: str) -> Path:
    return root / (name.replace('.', '/') + '.lean')


def split_lines(data: bytes):
    text = data.decode('utf-8')
    nl = '\r\n' if '\r\n' in text else '\n'
    return text.split(nl), nl


def header_end(lines) -> int:
    """Index just after the last import line; everything before it is comments, blanks, imports."""
    last, depth, first_code = -1, 0, len(lines)
    for i, line in enumerate(lines):
        s = line.strip()
        if depth:
            depth += s.count('/-') - s.count('-/')
            continue
        if not s or s.startswith('--') or s == 'module':
            continue
        if s.startswith('/-'):
            depth = s.count('/-') - s.count('-/')
            continue
        if IMPORT.match(s):
            last = i
            continue
        first_code = i
        break
    if last < 0:  # no imports: the header goes before the first command
        return first_code
    return last + 1


def conservative(path: Path) -> bool:
    data = path.read_bytes()
    lines, nl = split_lines(data)
    if lines and lines[0].strip() == 'module':
        return False
    end = header_end(lines)
    head = []
    for line in lines[:end]:
        m = IMPORT.match(line.strip())
        if m:
            if m.group(1) or m.group(2):
                raise ValueError(f'{path}: unexpected import form {line!r}')
            head.append('public import ' + m.group(3))
        else:
            head.append(line)
    body = lines[end:]
    out = ['module', ''] + head + ['', SECTION] + body
    path.write_bytes(nl.join(out).encode('utf-8'))
    return True


PREFIX = {'public': 'public import ', 'private': 'import ', 'all': 'import all '}


def add_attribute(lines, k: int, attr: str) -> None:
    """Add `attr` to the declaration whose keyword is on line index k, merging it into an
    existing attribute block (Lean allows one `@[...]` block per declaration)."""
    line = lines[k]
    kw = re.search(r'\b(def|abbrev|instance|opaque)\b', line)
    if kw is None:
        raise ValueError(f'no declaration keyword on line {k + 1}: {line!r}')
    if '@[' in line[:kw.start()]:
        lines[k] = line.replace('@[', '@[' + attr + ', ', 1)
        return
    # An attribute block on the preceding line(s) belongs to this declaration.
    j = k - 1
    if j >= 0 and re.fullmatch(r'\s*@\[[^\]]*\]\s*', lines[j]):
        lines[j] = lines[j].replace('@[', '@[' + attr + ', ', 1)
        return
    if j >= 0 and lines[j].lstrip().startswith('@['):
        raise ValueError(f'unusual attribute block before line {k + 1}; place by hand')
    indent = len(line) - len(line.lstrip())
    lines[k] = line[:indent] + '@[' + attr + '] ' + line[indent:]


def render(legacy: bytes, row: dict) -> bytes:
    """The module form of one legacy source under a plan row (see module_tighten.py)."""
    text = legacy.decode('utf-8')
    nl = '\r\n' if '\r\n' in text else '\n'
    lines = text.split(nl)
    if lines and lines[0].strip() == 'module':
        raise ValueError('already a module file')
    for line_no, attrs in sorted(row.get('attrs', {}).items(), key=lambda x: -int(x[0])):  # bottom-up: earlier lines still legacy
        for attr in attrs:
            add_attribute(lines, int(line_no) - 1, attr)
    end = header_end(lines)
    head, seen = [], set()
    for line in lines[:end]:
        m = IMPORT.match(line.strip())
        if not m:
            head.append(line)
            continue
        if m.group(1) or m.group(2):
            raise ValueError(f'unexpected import form {line!r}')
        for mod in m.group(3).split():
            seen.add(mod)
            head.append(PREFIX[row.get('imports', {}).get(mod, 'public')] + mod)
    if set(row.get('imports', {})) - seen:
        raise ValueError('plan names imports the file does not have: ' + repr(set(row['imports']) - seen))
    head += row.get('extra_imports', [])
    if row.get('section') == 'none':  # executed audit scripts: no declarations, no section
        return nl.join(['module', ''] + head + lines[end:]).encode('utf-8')
    section = SECTION if row.get('section', 'expose') == 'expose' else PLAIN_SECTION
    return nl.join(['module', ''] + head + ['', section] + lines[end:]).encode('utf-8')


def render_plan(root: Path, plan: dict, only=None) -> int:
    sys.path.insert(0, str(HERE / 'tools'))
    from module_tighten import legacy_sources  # noqa: E402
    names = sorted(only or plan['modules'])
    src = legacy_sources(names, plan['baseline_rev'])
    changed = 0
    for name in names:
        data = render(src[name], plan['modules'][name])
        path = module_path(root, name)
        if not path.is_file() or path.read_bytes() != data:
            path.write_bytes(data)
            changed += 1
    return changed


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('conservative')
    c.add_argument('--root', default=str(HERE))
    c.add_argument('--names-file', help='file with one module name per line')
    c.add_argument('modules', nargs='*')
    a = sub.add_parser('render')
    a.add_argument('plan')
    a.add_argument('--root', default=str(HERE))
    a.add_argument('--only', nargs='*')
    args = ap.parse_args()
    root = Path(args.root)
    if args.cmd == 'conservative':
        names = args.modules
        if args.names_file:
            names = names + Path(args.names_file).read_text(encoding='utf-8').split()
        if not names:
            inv = json.loads((HERE / 'MODULE_MIGRATION_INVENTORY.json').read_text(encoding='utf-8'))
            names = [n for n in inv['migration_order'] if inv['modules'][n]['package'] == 'lnf']
        done = sum(conservative(module_path(root, n)) for n in names)
        print(f'conservative form written to {done} of {len(names)} files')
        return 0
    plan = json.loads(Path(args.plan).read_text(encoding='utf-8'))
    print(f'rendered {render_plan(root, plan, args.only)} changed files')
    return 0


if __name__ == '__main__':
    sys.exit(main())
