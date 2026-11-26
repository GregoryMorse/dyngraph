"""Axiom-audit selected declarations of one compiled module, under the memory guard.

Usage (from lnf/formal, after `verify_serial.py --target <module>` passed):

    python tools/audit_module.py LNF.Irreducible.X "name1,name2,..." [--ns LNF.Reducible]

Writes .lake/scratch/Audit_<module>.lean (plain legacy header: it imports a
legacy module), runs `lean` on it through tools/memory_exec.py, and exits
non-zero unless every name reports only propext, Classical.choice and
Quot.sound (or no axioms).  Prints one line per distinct axiom set.
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import os
import re
import subprocess
import sys
from pathlib import Path

from lnf_formal_layout import formal_root
HERE = formal_root()
REPO = HERE.parent.parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def main() -> int:
    if len(sys.argv) < 3:
        print(__doc__)
        return 2
    module, names = sys.argv[1], sys.argv[2]
    ns = 'LNF.Irreducible'
    if '--ns' in sys.argv:
        ns = sys.argv[sys.argv.index('--ns') + 1]
    roots = [n.strip() if n.strip().startswith('LNF.') else f'{ns}.{n.strip()}'
             for n in names.split(',') if n.strip()]
    scratch = HERE / '.lake/scratch'
    scratch.mkdir(parents=True, exist_ok=True)
    src = scratch / f'Audit_{module.replace(".", "_")}.lean'
    src.write_text(f'import {module}\n' + ''.join(f'#print axioms {r}\n' for r in roots),
                   encoding='utf-8', newline='\n')
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join(str(p / '.lake/build/lib/lean')
                                       for p in (REPO / 'rfg_enum/formal', HERE))
    cmd = [sys.executable, 'tools/memory_exec.py', '--stats', '.lake/audit_scratch_memory.json',
           '--', 'lean', str(src.relative_to(HERE))]
    r = subprocess.run(cmd, cwd=HERE, env=env, capture_output=True, text=True, encoding='utf-8')
    out = r.stdout + r.stderr
    bad = []
    seen = {}
    for root in roots:
        e = re.escape(root)
        none = re.search(r"^'" + e + r"' does not depend on any axioms", out, re.M)
        used = re.search(r"^'" + e + r"' depends on axioms:\s*\[([^\]]*)\]", out, re.M)
        if none:
            ax = frozenset()
        elif used:
            ax = frozenset(x.strip() for x in used.group(1).split(',') if x.strip())
        else:
            bad.append(f'{root}: no audit output (unknown name or compile error)')
            continue
        if ax - ALLOWED:
            bad.append(f'{root}: disallowed {sorted(ax - ALLOWED)}')
        seen[ax] = seen.get(ax, 0) + 1
    for ax, k in seen.items():
        print(f'{k:4d}  {sorted(ax) if ax else "no axioms"}')
    if bad:
        print('\n'.join(bad))
        print(out[-3000:])
        return 1
    print(f'OK: {len(roots)} roots audited')
    return 0


if __name__ == '__main__':
    sys.exit(main())
