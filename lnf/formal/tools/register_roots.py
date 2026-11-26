"""Register a compiled LNF module and its proof roots in one step.

Usage (from lnf/formal):

    python tools/register_roots.py LNF.Irreducible.X "name1,name2,..." \
        [--claim irred:prop:worst] [--claim irred:alg:inc-driver] [--note "text"]

Names are given without the namespace prefix when they live in the module's
namespace; pass --ns LNF.Reducible for reducible modules (default
LNF.Irreducible).  Fully qualified names (starting with "LNF.") are kept.

The tool:
  1. appends `import <module>` to LNF.lean if absent;
  2. appends one `#print axioms` line per new root to the last
     LNF/AuditPartNN.lean, opening a new part when the last one would pass
     9,000 lines (repository rule: every Lean source <= 10,000 lines);
  3. refreshes the hash receipt LNF/AUDIT_SPLIT.json for exactly those files
     (part hashes/line counts, selector count, ordered-selector digest and,
     when a part is added, the wrapper hash);
  4. appends the roots to each --claim's proof_roots and, with --note, appends
     the note to its `remaining` text; --review/--status change those fields
     only when given (verified requires roots and --review exact);
  5. writes claims.json in its canonical form (indent 2, ASCII, CRLF);
  6. runs `inventory.py --render` and `inventory.py --check`.

It never removes roots, never changes a status and never edits the original_*
fields of the split receipt.  Axioms must already have been audited for every
name (see ROUND_PLAN.md, "Per-module loop").
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

from lnf_formal_layout import formal_root
from audit_layout import malformed_selectors, valid_root
HERE = formal_root()
PART_LIMIT = 9000


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def walk(o):
    if isinstance(o, dict):
        if 'id' in o and 'status' in o:
            yield o
        for v in o.values():
            yield from walk(v)
    elif isinstance(o, list):
        for v in o:
            yield from walk(v)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument('module')
    ap.add_argument('names')
    ap.add_argument('--names-file', help='extra names, one per line (for bulk registration)')
    ap.add_argument('--ns', default='LNF.Irreducible')
    ap.add_argument('--claim', action='append', default=[])
    ap.add_argument('--note', default='')
    ap.add_argument('--status', choices=('open', 'review', 'partial', 'verified', 'evidence_checked',
                                         'out_of_scope'))
    ap.add_argument('--review', choices=('pending', 'partial', 'review', 'exact'))
    a = ap.parse_args()
    if (a.status or a.review) and not a.claim:
        print('--status/--review need --claim')
        return 2

    names = [n.strip() for n in a.names.split(',') if n.strip()]
    if a.names_file:
        names += [n.strip() for n in Path(a.names_file).read_text(encoding='utf-8').splitlines()
                  if n.strip()]
    roots = [n if n.startswith('LNF.') else f'{a.ns}.{n}' for n in names]
    # Each root must be exactly one Lean-qualified name: a space-separated list stored as one root
    # (or written into one `#print axioms` line) is rejected before anything is written.
    bad = [r for r in roots if not valid_root(r)]
    if bad:
        print('malformed root names:', bad)
        return 2

    # 1. root import
    root = HERE / 'LNF.lean'
    text = root.read_text(encoding='utf-8')
    line = f'import {a.module}'
    if line not in text.splitlines():
        if not text.endswith('\n'):
            text += '\n'
        text += line + '\n'
        root.write_text(text, encoding='utf-8', newline='\n')
        print('added', line)

    # 2. audit parts
    receipt_path = HERE / 'LNF/AUDIT_SPLIT.json'
    receipt = json.loads(receipt_path.read_text(encoding='utf-8'))
    existing = set()
    for row in receipt['parts']:
        part_text = (HERE / row['path']).read_text(encoding='utf-8')
        malformed = malformed_selectors(part_text)
        if malformed:
            print(f"malformed selectors in {row['path']}:", malformed[:5])
            return 2
        existing |= set(re.findall(r'^#print axioms (\S+)$', part_text, re.M))
    new = [r for r in roots if r not in existing]
    if new:
        last = receipt['parts'][-1]
        lp = HERE / last['path']
        content = lp.read_text(encoding='utf-8')
        if len(content.splitlines()) + len(new) > PART_LIMIT:
            idx = len(receipt['parts']) + 1
            path = f'LNF/AuditPart{idx:02d}.lean'
            lp = HERE / path
            header = (HERE / receipt['parts'][0]['path']).read_text(encoding='utf-8').splitlines()
            # keep exactly the header lines of the first part (everything before the first #print)
            head = []
            for h in header:
                if h.startswith('#print axioms'):
                    break
                head.append(h)
            content = '\n'.join(head) + '\n'
            receipt['parts'].append({'path': path, 'sha256': '', 'lines': 0})
            wrapper = HERE / 'LNF/Audit.lean'
            w = wrapper.read_text(encoding='utf-8')
            w += f'public import LNF.AuditPart{idx:02d}\n'
            wrapper.write_text(w, encoding='utf-8', newline='\n')
            receipt['wrapper_sha256'] = sha(wrapper.read_bytes())
            print('opened', path)
        if not content.endswith('\n'):
            content += '\n'
        content += ''.join(f'#print axioms {r}\n' for r in new)
        lp.write_text(content, encoding='utf-8', newline='\n')
    # 3. refresh receipt for the current files
    allroots = []
    for row in receipt['parts']:
        data = (HERE / row['path']).read_bytes()
        assert len(data.splitlines()) <= 10000, row['path']
        row['sha256'] = sha(data)
        row['lines'] = len(data.splitlines())
        allroots += re.findall(r'^#print axioms (\S+)$', data.decode('utf-8'), re.M)
    assert len(allroots) == len(set(allroots)), 'duplicate audit root'
    receipt['selector_count'] = len(allroots)
    receipt['ordered_selectors_sha256'] = sha(('\n'.join(allroots) + '\n').encode())
    receipt_path.write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8', newline='\n')
    print(f'audit roots: +{len(new)} (total {len(allroots)})')

    # 4-5. claims
    if a.claim:
        cp = HERE / 'claims.json'
        d = json.loads(cp.read_bytes().decode('utf-8'))
        found = set()
        for c in walk(d):
            if c['id'] in a.claim:
                found.add(c['id'])
                for r in roots:
                    if r not in c['proof_roots']:
                        c['proof_roots'].append(r)
                if a.note:
                    c['remaining'] = c.get('remaining', '').rstrip() + ' ' + a.note.strip()
                if a.review:
                    c['statement_review'] = a.review
                if a.status:
                    if a.status == 'verified' and (not c['proof_roots'] or c['statement_review'] != 'exact'):
                        print(f"{c['id']}: verified needs proof roots and --review exact")
                        return 2
                    c['status'] = a.status
        missing = set(a.claim) - found
        if missing:
            print('unknown claim ids:', sorted(missing))
            return 2
        s = json.dumps(d, indent=2, ensure_ascii=True).replace('\n', '\r\n') + '\r\n'
        cp.write_bytes(s.encode('utf-8'))
        print('claims updated:', sorted(found))

    # 6. inventory
    for flag in ('--render', '--check'):
        r = subprocess.run([sys.executable, str(HERE / 'inventory.py'), flag], cwd=HERE,
                           capture_output=True, text=True)
        print(flag, (r.stdout + r.stderr).strip().splitlines()[-1:] or [''])
        if r.returncode:
            print(r.stdout[-2000:], r.stderr[-2000:])
            return r.returncode
    return 0


if __name__ == '__main__':
    sys.exit(main())
