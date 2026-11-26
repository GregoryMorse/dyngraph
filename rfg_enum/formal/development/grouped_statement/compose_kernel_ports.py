"""Compose independently checked native port reports without rechecking old roots.

No raw report is modified or relabeled. Shared declarations must agree in
source module, kind and exact dependency set; shared root axiom sets agree.
The six specifications must remain mutually implementation-independent.
"""
from pathlib import Path
import hashlib
import json
from validate_specification_boundary import bindings_ok

ROOT = Path(__file__).resolve().parent


def compose():
    paths = [ROOT / 'CORE_RECURRENCE_PORTS.json', ROOT / 'GROUPED_KERNEL_PORT.json']
    reports = [json.loads(path.read_text(encoding='utf-8')) for path in paths]
    assert [bindings_ok(report) for report in reports] == [5, 1]
    rows, roots, axioms = {}, [], {}
    for report in reports:
        native = report['native_audit']
        for row in native['declarations']:
            name = row['name']
            if name in rows:
                old = rows[name]
                assert old['source_module'] == row['source_module'] and old['kind'] == row['kind'], name
                assert set(old['dependencies']) == set(row['dependencies']), name
            else:
                rows[name] = row
        for row in native['root_axioms']:
            name = row['name']
            if name in axioms:
                assert set(axioms[name]['axioms']) == set(row['axioms']), name
            else:
                roots.append(name)
                axioms[name] = row
    native = dict(reports[0]['native_audit'], roots=roots,
        root_axioms=[axioms[name] for name in roots], declarations=list(rows.values()),
        raw_Lean_report=False)
    combined = dict(native_audit=native,
        bindings=[row for report in reports for row in report['bindings']],
        principal_roots=reports[0]['principal_roots'], official_comparator_pass=False,
        whole_paper_complete=False, raw_Lean_report=False,
        verified_report_composition={path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in paths})
    assert bindings_ok(combined) == 6
    return combined


if __name__ == '__main__':
    report = compose()
    print(json.dumps(dict(bindings=len(report['bindings']), roots=len(report['native_audit']['roots']),
                         declarations=len(report['native_audit']['declarations'])), indent=2))
