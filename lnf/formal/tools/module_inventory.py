"""Inventory the LNF Lean dependency closure for the module-system migration.

Usage (from lnf/formal):  python tools/module_inventory.py [--output MODULE_MIGRATION_INVENTORY.json]

Read-only.  Uses the unchanged check.dependency_sources() closure (every LNF
Lean file outside .lake plus the rfg_enum modules it imports) and records, per
module: package, path, physical lines, header kind (`module` or legacy),
direct local imports, dependency depth (0 = imports nothing local) and the
legacy modules a `module` file would be blocked by.  The migration order is
by increasing depth: a `module` file may import only `module` files, so every
file is migrated after all of its imports.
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
from pathlib import Path

from lnf_formal_layout import formal_root
HERE = formal_root()
sys.path.insert(0, str(HERE))
import check  # noqa: E402

IMPORT = re.compile(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)$", re.M)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument('--output', default='MODULE_MIGRATION_INVENTORY.json')
    a = ap.parse_args()
    sources = check.dependency_sources()
    mods = {}
    for path, content in sources.items():
        package = 'lnf' if path.is_relative_to(HERE) else 'rfg_enum'
        base = HERE if package == 'lnf' else check.ENUM
        name = '.'.join(path.relative_to(base).with_suffix('').parts)
        code = check.lean_code(content)
        first = next((ln.strip() for ln in code.splitlines() if ln.strip()), '')
        imports = [m for line in IMPORT.findall(code) for m in line.split()]
        mods[name] = {'package': package, 'path': path.relative_to(HERE.parent.parent).as_posix(),
                      'lines': len(content.splitlines()), 'header': 'module' if first == 'module' else 'legacy',
                      'imports': imports, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
    local = set(mods)
    depth: dict[str, int] = {}

    def d(n, stack=()):
        if n in depth:
            return depth[n]
        if n in stack:
            raise RuntimeError('cycle at ' + n)
        deps = [m for m in mods[n]['imports'] if m in local]
        depth[n] = 1 + max((d(m, stack + (n,)) for m in deps), default=-1)
        return depth[n]

    for n in mods:
        d(n)
    for n, row in mods.items():
        row['local_imports'] = [m for m in row['imports'] if m in local]
        row['depth'] = depth[n]
        row['blocked_by_legacy'] = (sorted(m for m in row['local_imports'] if mods[m]['header'] == 'legacy')
                                    if row['header'] == 'module' else [])
    importers = {}
    for n, row in mods.items():
        for m in row['local_imports']:
            importers.setdefault(m, []).append(n)
    lnf = {n: r for n, r in mods.items() if r['package'] == 'lnf'}
    summary = {
        'modules_total': len(mods),
        'lnf_modules': len(lnf),
        'rfg_enum_modules_in_closure': len(mods) - len(lnf),
        'lnf_legacy': sum(r['header'] == 'legacy' for r in lnf.values()),
        'lnf_module_header': sum(r['header'] == 'module' for r in lnf.values()),
        'rfg_enum_legacy_in_closure': sum(r['header'] == 'legacy' for n, r in mods.items() if r['package'] != 'lnf'),
        'module_files_blocked_by_legacy_imports': sorted(n for n, r in mods.items() if r['blocked_by_legacy']),
        'max_depth': max(depth.values()),
        'largest_lnf_files': sorted(((r['lines'], n) for n, r in lnf.items()), reverse=True)[:10],
        'files_over_9000_lines': sorted(n for n, r in mods.items() if r['lines'] > 9000),
        'most_imported': sorted(((len(v), k) for k, v in importers.items()), reverse=True)[:15],
        'by_top_directory': {},
    }
    for n, r in lnf.items():
        top = '.'.join(n.split('.')[:2]) if n.count('.') >= 1 else n
        b = summary['by_top_directory'].setdefault(top, {'modules': 0, 'lines': 0})
        b['modules'] += 1
        b['lines'] += r['lines']
    order = sorted(mods, key=lambda n: (depth[n], n))
    out = {'schema': 'lnf_module_migration_inventory_v1', 'summary': summary,
           'migration_order': order, 'modules': {n: mods[n] for n in order}}
    (HERE / a.output).write_text(json.dumps(out, indent=1) + '\n', encoding='utf-8', newline='\n')
    print(json.dumps(summary, indent=1)[:4000])
    return 0


if __name__ == '__main__':
    sys.exit(main())
