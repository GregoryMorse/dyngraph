"""Remove only unused elaboration helpers after typed proof-slot rendering.

Keep every mathematical clause and all eight non-helper native principal
roots. Three GraphIso constructors were literal-source helpers, not claims;
their complete native definitions/audit remain in verified support. Compute
closure from native type/non-proof dependencies AND remaining source tokens,
and preserve every local-instance declaration. No surviving body is changed.
"""
from pathlib import Path
import hashlib
import json
import re
import argparse

from compose_kernel_ports import compose

ROOT = Path(__file__).resolve().parent
SOURCE_HELPERS = {'ReducibleFlow.Formal.GraphIso.' + name for name in ('refl', 'symm', 'trans')}
HEAD = re.compile(r'(?m)^(?:noncomputable )?(?:def|abbrev|theorem|instance|class|structure|inductive)\s+([^\s({:]+)')


def spans(text):
    output = {}
    for namespace in ('Formal', 'Statement'):
        begin = text.index('namespace ReducibleFlow.' + namespace + '\n')
        finish = text.index('end ReducibleFlow.' + namespace + '\n', begin)
        region = text[begin:finish]
        heads = list(HEAD.finditer(region))
        for index, match in enumerate(heads):
            end = heads[index + 1].start() if index + 1 < len(heads) else len(region)
            command = re.search(r'(?m)^(?:attribute|end|namespace|section|open)\b', region[match.end():end])
            if command:
                end = match.end() + command.start()
            output['ReducibleFlow.' + namespace + '.' + match[1]] = (
                begin + match.start(), begin + end, region[match.start():end])
    return output


def build(principal_only=False):
    source_directory = ROOT / 'proof_slots_elections'
    directory = ROOT / ('principal_core' if principal_only else 'compact_core')
    stem = 'PrincipalCore' if principal_only else 'CompactCore'
    directory.mkdir(exist_ok=True)
    source = source_directory / 'CompactElectionChallenge.lean'
    text = source.read_text(encoding='utf-8')
    declarations = spans(text)
    build = json.loads((source_directory / 'BUILD_REPORT.json').read_text())
    assert set(declarations) == set(build['declarations'])
    boundary = compose()
    reprinted = {row['name'] for row in build['proof_slot_reprinting']['declarations']}
    diagnostics = {row['name']: row for row in json.loads(
        (ROOT / 'PROOF_SLOT_REPRINTS.json').read_text(encoding='utf-8'))['declarations']}
    rows = {row['name']: dict(row) for row in boundary['native_audit']['declarations']}
    implementations = {binding['implementation'] for binding in boundary['bindings']}
    literal = json.loads((ROOT / 'candidate_kernel/PORT_DEPENDENCIES.json').read_text(encoding='utf-8'))
    # Unreprinted source still contains its original proof terms and method
    # notation (e.g. iso.symm). Keep the earlier full audited dependencies for
    # those bodies; lexical tokens alone cannot resolve all method notation.
    for row in literal['declarations']:
        if row['name'] in rows and row['name'] not in reprinted | implementations:
            assert row['source_module'] == rows[row['name']]['source_module']
            assert set(rows[row['name']]['dependencies']) <= set(row['dependencies'])
            rows[row['name']] = row
    for binding in boundary['bindings']:
        rows[binding['implementation']]['dependencies'] = binding['implementation_type_dependencies']

    def parent(name):
        while name not in declarations and '.' in name:
            name = name.rsplit('.', 1)[0]
        return name if name in declarations else None

    edges = {name: set() for name in declarations}
    for name, row in rows.items():
        owner = parent(name)
        if owner and owner not in reprinted:
            edges[owner].update(target for dependency in row['dependencies']
                                if (target := parent(dependency)) and target != owner)
    for owner in reprinted:
        row = diagnostics[owner]
        assert row['native_value_definitionally_equal']
        edges[owner].update(target for dependency in row['transformed_type_and_nonproof_dependencies']
                            if (target := parent(dependency)) and target != owner)
    for name, (_, _, value) in declarations.items():
        tokens = set(re.findall(r'[\w.]+', value))
        tokens.update('.'.join(parts[:end]) for token in tuple(tokens)
                      for parts in [token.split('.')]
                      for end in range(1, len(parts)))
        # Account conservatively for Lean's enclosing-namespace resolution.
        namespace = name.rsplit('.', 1)[0]
        scopes = [''] + [namespace[:index + 1] for index, char in enumerate(namespace) if char == '.'] + [namespace + '.']
        if name.startswith('ReducibleFlow.Statement.'):
            scopes.append('ReducibleFlow.Formal.')
        edges[name].update(other for other in declarations if other != name and
                          any(other.startswith(scope) and other[len(scope):] in tokens for scope in scopes))
    if principal_only:
        links = json.loads((ROOT / 'RECURRENCE_PORT_CONSTRAINTS.json').read_text(encoding='utf-8'))
        assert links['permitted_axioms_only'] is True
        assert {row['name'] for row in links['root_axioms']} == {
            'ReducibleFlow.Statement.recurrence_core_determines_ports',
            'ReducibleFlow.Statement.recurrence_core_port_constraints_iff'}
        roots = [name for name in boundary['principal_roots'] if name not in SOURCE_HELPERS]
    else:
        roots = [name for name in boundary['native_audit']['roots'] if name not in SOURCE_HELPERS]
    assert SOURCE_HELPERS <= set(boundary['principal_roots'])
    # Existing implicit-instance elaboration stays available even though the
    # native proof-erased expression need not mention its proof constant.
    roots += [name for name, (_, _, value) in declarations.items() if value.startswith('instance ')]
    for group in re.findall(r'attribute \[local instance\] ([^\n]+)', text):
        roots += ['ReducibleFlow.Statement.' + short for short in group.split()]
    seen = set()

    def visit(name):
        if name not in rows and name not in declarations:
            assert not name.startswith('ReducibleFlow.'), name
            return
        owner = parent(name)
        if owner and owner not in seen:
            seen.add(owner)
            for child in edges[owner]:
                visit(child)

    for name in roots:
        visit(name)
    assert 'ReducibleFlow.Statement.recurrence_core_package' in seen
    removed = sorted(set(declarations) - seen)
    for name in sorted(removed, key=lambda name: declarations[name][0], reverse=True):
        begin, end, _ = declarations[name]
        text = text[:begin] + text[end:]
    target = directory / (stem + 'Challenge.lean')
    target.write_bytes(text.encode())
    solution = ('module\npublic import RecurrencePortLinks\n'.encode() if principal_only else
                (source_directory / 'CompactElectionSolution.lean').read_bytes())
    (directory / (stem + 'Solution.lean')).write_bytes(solution)
    config = json.loads((source_directory / 'comparator.json').read_text())
    config.update(challenge_module=stem + 'Challenge', solution_module=stem + 'Solution',
                  theorem_names=[name for name in config['theorem_names'] if parent(name) in seen])
    (directory / 'comparator.json').write_bytes((json.dumps(config, indent=2) + '\n').encode())
    build.update(lines=len(text.splitlines()), bytes=len(text.encode()), sha256=hashlib.sha256(text.encode()).hexdigest(),
        declarations=sorted(seen), named_proposition_targets=config['theorem_names'],
        theorem_targets=len(config['theorem_names']),
        unused_literal_source_helpers_separated=removed,
        principal_roots_preserved=[name for name in boundary['principal_roots'] if name not in SOURCE_HELPERS],
        source_only_root_helpers_retained_in_complete_native_support=sorted(SOURCE_HELPERS),
        repeated_port_wrappers_in_verified_support_only=principal_only,
        no_mathematical_contract_field_changed=True,
        within_Challenge_caps=len(text.splitlines()) <= 1000 and len(text.encode()) <= 102400,
        standalone_and_type_receipt_comparison_pass=False, official_Comparator_Lean_NanoDa_pass=False,
        inputs={**build['inputs'], source.relative_to(ROOT).as_posix(): hashlib.sha256(source.read_bytes()).hexdigest(),
                'candidate_kernel/PORT_DEPENDENCIES.json': hashlib.sha256(
                    (ROOT / 'candidate_kernel/PORT_DEPENDENCIES.json').read_bytes()).hexdigest(),
                Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
    (directory / 'BUILD_REPORT.json').write_bytes((json.dumps(build, indent=2) + '\n').encode())
    inspector = ('module\npublic meta import DeclarationBinderAudit\n'
        'public meta import RegisteredChallengeAudit\nimport all ' + stem + 'Challenge\n'
        'set_option maxHeartbeats 0\n\n#audit_declaration_binders [\n' +
        ',\n'.join('  ' + name for name in build['declarations']) +
        '\n] to "' + stem.lower() + '_binders.json"\n\n'
        '#audit_registered ' + stem + 'Challenge using [\n' +
        ',\n'.join('  ' + name for name in config['definition_names']) +
        '\n] to "' + stem.lower() + '_data.json"\n')
    (ROOT / ('Inspect' + stem + '.lean')).write_bytes(inspector.encode())
    print(json.dumps(dict(lines=build['lines'], bytes=build['bytes'], removed_helpers=removed), indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--principal-only', action='store_true')
    build(parser.parse_args().principal_only)
