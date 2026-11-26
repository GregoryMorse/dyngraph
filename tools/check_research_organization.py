"""Sequential before/after layout controls; never compiles Lean or rewrites receipts."""
from __future__ import annotations
import ast
from hashlib import sha256
import importlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from organize_verification import verify
from research_layout import records, resolve_path, source_matches_receipt


def failure_signature(text):
    lines = [line for line in text.splitlines() if re.match(
        r'^(ValueError|AssertionError|ModuleNotFoundError|ImportError|FileNotFoundError|RuntimeError|FAIL:|ERROR:)', line)]
    for record in reversed(records()):
        for row in sorted(record['moves'], key=lambda row: -len(row['new'])):
            lines = [line.replace(row['new'], row['old']).replace(
                row['new'].replace('/', '\\'), row['old'].replace('/', '\\')) for line in lines]
    return lines


def main():
    snapshot = verify()
    _, layout = records()
    ast_count = 0
    for row in layout['moves']:
        if row['new'].endswith('.py'):
            ast.parse((ROOT / row['new']).read_bytes(), filename=row['new'])
            ast_count += 1
        assert resolve_path(ROOT / row['old']) == ROOT / row['new'], row['old']
    sys.path.insert(0, str(ROOT / 'lnf/formal/verify'))
    import source_dfs_d3_binding as base
    import source_dfs_adoption_binding as adoption
    import source_dfs_child_binding as child
    values = {p.name: sha256(raw).hexdigest() for p, raw in base.products().items()}
    for name, fn in [('computed_adoption', adoption.products), ('computed_child', child.products)]:
        try:
            values[name] = sha256(fn()).hexdigest()
        except Exception as error:
            values[name] = dict(pre_existing_exception=type(error).__name__, message=str(error))
    before = json.loads((ROOT / 'tools/layout/checks/20261111/computed_before.json').read_text())
    assert values == before, 'Computed source-binding bytes or pre-existing failure changed'
    remote_text = (ROOT / 'lnf/formal/tools/verify_remote.py').read_text(encoding='utf-8')
    old_rows = {row['old']: row for row in layout['moves']}
    remote_pins = {}
    for field, name in [('CHECK_SHA', 'lnf/formal/check.py'),
                        ('SERIAL_SHA', 'lnf/formal/tools/verify_serial.py'),
                        ('AUDIT_LAYOUT_SHA', 'lnf/formal/audit_layout.py')]:
        expected = re.search(field + r' = [\x22\x27]([0-9a-f]+)', remote_text).group(1)
        previous_pass = old_rows[name]['before_sha256'] == expected
        actual_pass = source_matches_receipt(ROOT / name, expected)
        assert actual_pass == previous_pass, ('Changed frozen pin result', field)
        remote_pins[field] = actual_pass
    assert not source_matches_receipt(ROOT / 'lnf/formal/check.py', '0' * 64)
    assert resolve_path(ROOT / 'lnf/formal/FUTURE_LAYOUT_TEST.json') == ROOT / 'lnf/formal/verify/reports/FUTURE_LAYOUT_TEST.json'
    assert resolve_path(ROOT / 'lnf/formal/claims.json') == ROOT / 'lnf/formal/claims.json'
    rows = []
    baseline = json.loads((ROOT / 'tools/layout/checks/20261111/baseline.json').read_text())
    for old in baseline:
        args = [resolve_path(ROOT / old['args'][0]).relative_to(ROOT).as_posix(), *old['args'][1:]]
        result = subprocess.run([sys.executable, '-B', *args], cwd=ROOT, text=True, capture_output=True)
        row = dict(args=args, exit_code=result.returncode, stdout=result.stdout, stderr=result.stderr)
        rows.append(row)
        print(args[0], result.returncode, flush=True)
        assert result.returncode == old['exit_code'], ('Changed result', row)
        assert failure_signature(result.stderr) == failure_signature(old['stderr']), ('Changed failure', row)
        assert result.stdout == old['stdout'], ('Changed output', row)
    sys.path.insert(0, str(ROOT / 'dom/verify'))
    for name in ('lnf_bench_dommethods', 'lnf_bench_domrealcfg', 'lnf_dom_baselines'):
        importlib.import_module(name)
    sys.path.insert(0, str(ROOT / 'lnf'))
    artifact_members = {}
    for module in ('make_lnf_artifact_red', 'make_lnf_artifact_irred', 'make_dom_artifact'):
        if module == 'make_dom_artifact':
            sys.path.insert(0, str(ROOT / 'dom'))
        item = importlib.import_module(module)
        for entry in item.MANIFEST:
            assert (ROOT / entry[0]).is_file(), (module, entry[0])
        artifact_members[module] = len(item.MANIFEST)
    receipts = hashes = 0
    for path in (ROOT / 'dom/verify').glob('*.json'):
        data = json.loads(path.read_text(encoding='utf-8'))
        if isinstance(data, dict) and isinstance(data.get('source_sha256'), dict):
            receipts += 1
            for name, expected in data['source_sha256'].items():
                assert source_matches_receipt(ROOT / 'dom/verify' / name, expected), (path.name, name)
                hashes += 1
    output = ROOT / 'tools/layout/checks/20261111/gate_after.json'
    gate = subprocess.run([sys.executable, '-B', 'dom/verify/dom_family_query_gate_audit.py',
        '--random', '0', '--output', str(output)], cwd=ROOT, text=True, capture_output=True)
    print(gate.stdout, end='', flush=True)
    if gate.returncode:
        print(gate.stderr, end='', file=sys.stderr, flush=True)
    assert gate.returncode == 0
    snapshot = verify()
    result = dict(status='PASS_NO_NEW_FAILURES', relocation=snapshot,
        parsed_python=ast_count, computed_binding_bytes_unchanged=True,
        controls=rows, pre_existing_failed_controls=sum(row['exit_code'] != 0 for row in rows),
        artifact_inventory_members=artifact_members, historical_dom_manifests=receipts,
        historical_dom_source_hashes=hashes, gate_result=str(output.relative_to(ROOT)),
        remote_pin_profile_unchanged=remote_pins, remote_jobs_started=0,
        support_source_sha256={name: sha256((ROOT / name).read_bytes()).hexdigest() for name in
            ('tools/research_layout.py', 'tools/organize_verification.py',
             'tools/check_research_organization.py', 'lnf/formal/verify/lnf_formal_layout.py',
             'dom/verify/dom_verification_layout.py')},
        lean_compiled=False, proof_status_changed=False, files_deleted=0)
    (ROOT / 'tools/layout/checks/20261111/after.json').write_text(
        json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: value for key, value in result.items() if key != 'controls'}, indent=2))


if __name__ == '__main__':
    main()
