"""Compare two `#print axioms` audit logs root by root (module migration check).

Usage (from lnf/formal):

    python tools/axiom_log_compare.py BASE_PART.log NEW_PART.log [--report FILE.json]

Every root of the baseline log must appear in the new log, in the same order, and its
axiom set must be a subset of the baseline set (and of the permitted axioms
``propext``, ``Classical.choice``, ``Quot.sound``).  A strict subset is reported
individually: the module system abstracts and re-elaborates some auxiliary proof
terms, so a theorem may stop depending on ``Classical.choice`` without any change of
statement.  Any root that is missing, extra, reordered, depends on an axiom outside
the permitted set, gains an axiom, or reports ``sorryAx`` fails the comparison.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

PERMITTED = {'propext', 'Classical.choice', 'Quot.sound'}
LINE = re.compile(r"^'(?P<n>.+)' (?:depends on axioms: \[(?P<a>[^\]]*)\]|does not depend on any axioms)\s*$")


def parse(path: Path):
    roots, order = {}, []
    other = []
    records = []
    for line in path.read_text(encoding='utf-8').splitlines():
        if line[:1].isspace() and records:  # Lean wraps long axiom lists onto indented lines
            records[-1] += ' ' + line.strip()
        else:
            records.append(line)
    for line in records:
        m = LINE.match(line)
        if not m:
            if line.strip():
                other.append(line)
            continue
        axioms = {x.strip() for x in (m.group('a') or '').split(',') if x.strip()}
        if m.group('n') in roots:
            raise SystemExit(f'duplicate root {m.group("n")} in {path}')
        roots[m.group('n')] = axioms
        order.append(m.group('n'))
    return roots, order, other


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument('base')
    ap.add_argument('new')
    ap.add_argument('--report')
    a = ap.parse_args()
    b, bo, b_other = parse(Path(a.base))
    n, no, n_other = parse(Path(a.new))
    missing = [x for x in bo if x not in n]
    extra = [x for x in no if x not in b]
    unpermitted = sorted(x for x in no if not n[x] <= PERMITTED)
    gained = sorted(x for x in bo if x in n and not n[x] <= b[x])
    subset = sorted(x for x in bo if x in n and n[x] < b[x])
    report = {
        'base': a.base, 'new': a.new, 'roots_base': len(bo), 'roots_new': len(no),
        'missing': missing, 'extra': extra, 'order_identical': bo == no,
        'unpermitted_axioms': unpermitted, 'gained_axioms': gained,
        'identical': sum(1 for x in bo if x in n and n[x] == b[x]),
        'strict_subset': {x: {'base': sorted(b[x]), 'new': sorted(n[x])} for x in subset},
        'unparsed_lines_base': b_other[:20], 'unparsed_lines_new': n_other[:20],
    }
    report['ok'] = (not missing and not extra and report['order_identical'] and not unpermitted
                    and not gained and not n_other)
    if a.report:
        Path(a.report).write_text(json.dumps(report, indent=1) + '\n', encoding='utf-8')
    print(json.dumps(report, indent=1))
    return 0 if report['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())
