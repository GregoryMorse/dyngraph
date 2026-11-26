"""Execute every split axiom-audit part and check its complete output.

Run under the guard, after `verify_serial.py --target LNF.AuditAliases` passed:

    python tools/memory_exec.py --stats .lake/audit_parts_memory.json -- python tools/run_audit_parts.py

Each part listed in LNF/AUDIT_SPLIT.json is elaborated with `lean -j1 <part>`
(the invocation of verify_serial.py's checker route), sequentially, with the
same LEAN_PATH.  The output is parsed by the unchanged
audit_layout.parse_axiom_audit against that part's selectors and the three
permitted axioms; every selector must report exactly once.  A summary is
written to .lake/lean435_serial/audit_parts_report.json and each raw log to
.lake/lean435_serial/<Part>_axiom_audit.log.  Exit status is non-zero on any
failure.  This tool never edits the receipt.
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

from lnf_formal_layout import formal_root
HERE = formal_root()
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))
import audit_layout  # noqa: E402
import check  # noqa: E402

STATE = HERE / '.lake/lean435_serial'


def main() -> int:
    os.chdir(HERE)
    lean = str(Path(check.lake_executable()).with_name('lean.exe' if os.name == 'nt' else 'lean'))
    version = subprocess.run([lean, '--version'], capture_output=True, text=True, check=True).stdout.strip()
    if '4.35.0-rc3' not in version:
        raise RuntimeError('Unexpected Lean version: ' + version)
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join(str(p / '.lake/build/lib/lean') for p in (REPO / 'rfg_enum/formal', HERE))
    report = {'started_utc': datetime.now(timezone.utc).isoformat(), 'lean_version': version, 'parts': []}
    ok = True
    for part in audit_layout.audit_paths():
        content = (HERE / part).read_text(encoding='utf-8')
        roots = re.findall(r'^#print axioms (\S+)$', content, re.M)
        result = subprocess.run([lean, '-j1', part], cwd=HERE, env=env, capture_output=True,
                                text=True, encoding='utf-8')
        output = result.stdout + result.stderr
        (STATE / (Path(part).stem + '_axiom_audit.log')).write_text(output, encoding='utf-8')
        row = {'part': part, 'sha256': hashlib.sha256((HERE / part).read_bytes()).hexdigest(),
               'selectors': len(roots), 'returncode': result.returncode}
        try:
            if result.returncode:
                raise ValueError(f'lean exited {result.returncode}')
            observed = audit_layout.parse_axiom_audit(output, roots, check.ALLOWED_AXIOMS)
            sets = {}
            for axioms in observed.values():
                key = ','.join(axioms) or '(none)'
                sets[key] = sets.get(key, 0) + 1
            row.update(passed=True, axiom_sets=sets)
        except Exception as error:  # report, never mask
            ok = False
            row.update(passed=False, error=str(error)[:2000], output_tail=output[-3000:])
        report['parts'].append(row)
        print(json.dumps({k: v for k, v in row.items() if k != 'output_tail'}), flush=True)
    report['finished_utc'] = datetime.now(timezone.utc).isoformat()
    report['all_parts_passed'] = ok
    report['total_selectors'] = sum(r['selectors'] for r in report['parts'])
    (STATE / 'audit_parts_report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('ALL AUDIT PARTS PASSED' if ok else 'AUDIT PART FAILURE', report['total_selectors'])
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
