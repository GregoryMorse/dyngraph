"""Check whether the saved full-audit receipt covers the current inputs; no Lean runs."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'verify'))
from lnf_formal_layout import formal_root

PIN = 'leanprover/lean4:v4.35.0-rc3'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def receipt_errors(report, expected):
    """Compare independently computed live facts, including the complete selector set."""
    errors = []
    for key, value in expected.items():
        if key != 'roots' and report.get(key) != value:
            errors.append(f'{key} differs from the current inputs')
    if report.get('toolchain') != PIN:
        errors.append('the required Lean toolchain is not certified')
    if report.get('paper_fully_verified') != {'red': True, 'irred': True}:
        errors.append('both paper completion gates have not passed')
    audited = report.get('audited_roots', {})
    if set(audited) != set(expected['roots']):
        errors.append('the audited selector set differs from the current audit')
    if any(not isinstance(a, list) or not set(a) <= ALLOWED_AXIOMS for a in audited.values()):
        errors.append('the receipt contains an unpermitted axiom')
    if not report.get('checked_at_utc'):
        errors.append('the receipt has no audit timestamp')
    return errors


def current_receipt(report_path=None, *, public_checkout=False):
    """Return (report, errors), failing closed if a required input is unavailable."""
    here = formal_root()
    repo = here.parent.parent
    report = None
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    try:
        import check
        from audit_layout import audit_roots
        report = json.loads((report_path or here / 'verification_report.json').read_text(encoding='utf-8'))
        claims = json.loads((here / 'claims.json').read_text(encoding='utf-8'))
        rows = claims['claims']
        expected = {
            'toolchain': (here / 'lean-toolchain').read_text().strip(),
            'source_sha256': {p.relative_to(repo).as_posix(): sha(p) for p in check.dependency_sources()},
            'claims_sha256': sha(here / 'claims.json'),
            'papers_sha256': claims['papers_sha256'],
            'ledger_tools_sha256': {n: sha(here / n) for n in ('inventory.py', 'scope.py', 'check.py', 'audit_layout.py')},
            'roots': audit_roots(),
            'paper_fully_verified': {
                p: all(r['status'] in {'verified', 'evidence_checked', 'out_of_scope'}
                       for r in rows if r['paper'] == p) for p in ('red', 'irred')},
            'counts': {p: {s: sum(r['paper'] == p and r['status'] == s for r in rows)
                           for s in ('verified', 'partial', 'review', 'open', 'evidence_checked', 'out_of_scope')}
                       for p in ('red', 'irred')},
        }
        errors = receipt_errors(report, expected)
        for name, digest in {**claims['papers_sha256'], **claims['binding_inputs_sha256']}.items():
            path = repo / name
            if public_checkout and name in claims['papers_sha256'] and not path.exists():
                continue
            if sha(path) != digest:
                errors.append(f'claim-bound input changed: {name}')
        return report, errors
    except (OSError, ValueError, KeyError, AssertionError, TypeError) as error:
        return report, [f'receipt validation could not complete: {error}']


if __name__ == '__main__':
    report, errors = current_receipt()
    print(json.dumps({'hash_matched_full_audit': not errors, 'errors': errors,
                      'checked_at_utc': report.get('checked_at_utc') if report else None}, indent=2))
    raise SystemExit(bool(errors))
