"""Build the election entry using two independently specified producer ports.

The original literal builder is reused unchanged. Its source text is not
modified: only a derived dependency manifest is given to it, and two complete
definition bodies are replaced by explicitly registered named values after
emission. Four new compared theorems supply satisfaction and uniqueness.
All original twelve principal field types and their theorem roots remain.
The actual primitive programs remain in the Solution and supporting corpus.
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

import prepare_sigma_port_report as prerequisites
from validate_specification_boundary import bindings_ok

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'linked_recurrence'
FORMAL = ROOT.parent.parent
PERMITTED = {'propext', 'Classical.choice', 'Quot.sound'}


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare():
    main = read(ROOT / 'AUTHOR_RECURRENCE_DEPENDENCIES.json')
    boundary = read(ROOT / 'LINKED_PRODUCER_BINDINGS.json')
    # This validates typed native satisfaction, uniqueness, original proof
    # axioms, and the absence of every bound implementation from the complete
    # dependency closure of its independent specification and declared type.
    bindings_ok(boundary)
    native = boundary['native_audit']
    assert main['permitted_axioms_only'] and native['permitted_axioms_only']
    rows = {row['name']: dict(row) for row in main['declarations']}
    for row in native['declarations']:
        if row['name'] not in rows:
            rows[row['name']] = dict(row)
        else:
            old = rows[row['name']]
            assert old['source_module'] == row['source_module'], row['name']
            # The newer inspector erases proof-only subterms. Retaining the
            # union is conservative and cannot remove runtime computation.
            old['dependencies'] = sorted(set(old['dependencies']) | set(row['dependencies']))
    ports = boundary['bindings']
    assert {row['implementation'] for row in ports} == {
        'ReducibleFlow.Statement.cOrdinaryPrimitive',
        'ReducibleFlow.Statement.bareEveryWordFraction',
    }
    roots = list(main['roots'])
    axioms = {row['name']: row for report in (main, native) for row in report['root_axioms']}
    for port in ports:
        name = port['implementation']
        assert name in rows
        rows[name]['dependencies'] = port['implementation_type_dependencies']
        for field in ('satisfaction', 'uniqueness'):
            assert port[field] in axioms
            roots.append(port[field])
    seen = set()

    def visit(name):
        if not name.startswith('ReducibleFlow.') or name in seen:
            return
        assert name in rows, ('Missing audited dependency', name)
        seen.add(name)
        for child in rows[name]['dependencies']:
            visit(child)

    for root in roots:
        visit(root)
    derived = dict(whole_paper_complete=False, roots=roots,
        root_axioms=[axioms[name] for name in roots], permitted_axioms_only=True,
        declarations=[row for name, row in rows.items() if name in seen])
    support = read(ROOT / 'registry_scope_evidence/SUPPORT_DEPENDENCIES.json')
    extras = [read(ROOT / 'registry_scope_evidence/PORT_PREREQUISITES.json'),
              read(ROOT / 'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json')]
    # These proof fields are literal structure terms, not `by` blocks, in
    # their original source. The kernel erases them from the runtime closure,
    # but standalone elaboration must still see their audited prerequisites.
    additions = {
        'ReducibleFlow.Formal.sccSetoid': [
            'ReducibleFlow.Formal.sameSCC_refl',
            'ReducibleFlow.Formal.sameSCC_symm',
            'ReducibleFlow.Formal.sameSCC_trans'],
        'ReducibleFlow.Formal.permutationOrbitSetoid': [
            'ReducibleFlow.Formal.same_permutation_orbit_refl',
            'ReducibleFlow.Formal.same_permutation_orbit_symm',
            'ReducibleFlow.Formal.same_permutation_orbit_trans'],
    }
    rules = prerequisites.base.SOURCE_REQUIREMENTS
    assert not additions.keys() & rules.keys()
    rules.update(additions)
    try:
        derived = prerequisites.augment(derived, support, extras)
    finally:
        for name in additions:
            del rules[name]
    derived['port_derivation']['literal_equivalence_proof_prerequisites'] = additions
    derived['named_port_derivation'] = dict(
        principal_roots_preserved=main['roots'],
        registered_ports=ports,
        body_substitution_only_at_registered_unique_ports=True,
        source_reports={path.name: digest(path) for path in (
            ROOT / 'AUTHOR_RECURRENCE_DEPENDENCIES.json',
            ROOT / 'LINKED_PRODUCER_BINDINGS.json')},
        raw_Lean_report=False)
    return derived, ports


def replace_body(text, full_name):
    short = full_name.removeprefix('ReducibleFlow.Statement.')
    pattern = re.compile(r'(?m)^def ' + re.escape(short) + r'(?=[\s(:{])')
    hits = list(pattern.finditer(text))
    assert len(hits) == 1, full_name
    start = hits[0].start()
    end = text.index('\n\n', start)
    body = text[start:end]
    assignment = body.index(':=')
    return text[:start] + body[:assignment] + ':= by sorry' + text[end:]


if __name__ == '__main__':
    OUT.mkdir(exist_ok=True)
    derived, ports = prepare()
    path = OUT / 'PORT_DEPENDENCIES.json'
    path.write_bytes((json.dumps(derived, indent=2) + '\n').encode())
    subprocess.run([sys.executable, str(ROOT / 'build_mathematical_interface.py'),
        '--formal', str(FORMAL), '--report', str(path), '--output', str(OUT),
        '--challenge', 'LinkedRecurrenceChallenge', '--solution', 'LinkedRecurrenceSolution',
        '--proof-module', 'LinkedRecurrenceRoot'], check=True)
    challenge = OUT / 'LinkedRecurrenceChallenge.lean'
    text = challenge.read_text(encoding='utf-8')
    for port in ports:
        text = replace_body(text, port['implementation'])
    text = text.replace('public import Mathlib.Data.Nat.Choose.Sum\n',
        'public import Mathlib.Data.Nat.Choose.Sum\n'
        'public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic\n')
    challenge.write_bytes(text.encode('utf-8'))
    config = read(OUT / 'comparator.json')
    config['definition_names'] = sorted(row['implementation'] for row in ports)
    (OUT / 'comparator.json').write_bytes((json.dumps(config, indent=2) + '\n').encode())
    build = read(OUT / 'BUILD_REPORT.json')
    build.update(lines=len(text.splitlines()), bytes=len(text.encode()), sha256=digest(challenge),
        named_implementation_ports=config['definition_names'],
        all_twelve_principal_fields_unchanged=True,
        named_ports_have_native_satisfaction_and_complete_uniqueness=True,
        independent_Challenge_elaborated=False,
        actual_registered_data_hole_audit_pass=False,
        official_Comparator_Lean_NanoDa_pass=False,
        within_Challenge_caps=len(text.splitlines()) <= 1000 and len(text.encode()) <= 102400,
        inputs={**build['inputs'], Path(__file__).name: digest(Path(__file__)),
                'LINKED_PRODUCER_BINDINGS.json': digest(ROOT / 'LINKED_PRODUCER_BINDINGS.json')})
    (OUT / 'BUILD_REPORT.json').write_bytes((json.dumps(build, indent=2) + '\n').encode())
    print(json.dumps({key: build[key] for key in (
        'lines', 'bytes', 'within_Challenge_caps', 'named_implementation_ports',
        'all_twelve_principal_fields_unchanged', 'official_Comparator_Lean_NanoDa_pass')}, indent=2))
