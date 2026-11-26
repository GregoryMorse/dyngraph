"""Drop a module and every module that (transitively) imports it from the
serial build cache, so the next `verify_serial.py --target` recompiles them.

Usage (from lnf/formal):  python tools/purge_cache.py LNF.Irreducible.X [more modules]
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import json
import re
import sys
from pathlib import Path

from lnf_formal_layout import formal_root
HERE = formal_root()
CACHE = HERE / '.lake/lean435_serial/compiled.json'


def main() -> int:
    importers: dict[str, set[str]] = {}
    for p in (HERE / 'LNF').rglob('*.lean'):
        name = '.'.join(p.relative_to(HERE).with_suffix('').parts)
        for m in re.findall(r'^(?:public\s+)?import\s+(?:all\s+)?(\S+)',
                            p.read_text(encoding='utf-8', errors='replace'), re.M):
            importers.setdefault(m, set()).add(name)
    todo = list(sys.argv[1:])
    drop = set()
    while todo:
        m = todo.pop()
        if m in drop:
            continue
        drop.add(m)
        todo += importers.get(m, ())
    cache = json.loads(CACHE.read_text(encoding='utf-8'))
    gone = [m for m in drop if cache['modules'].pop(m, None) is not None]
    CACHE.write_text(json.dumps(cache, indent=2), encoding='utf-8')
    print(f'purged {len(gone)} cached modules')
    return 0


if __name__ == '__main__':
    sys.exit(main())
