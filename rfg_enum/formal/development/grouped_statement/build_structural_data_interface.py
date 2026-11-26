"""Build explicit, uniquely specified record ports for exact comparison.

All eight equations are principal in StructuralDataSpecification. Individual
predicate/satisfaction/uniqueness wrappers remain in the complete native
support audit, rather than duplicating the same eight equations in Challenge.
No checker, mathematical clause or implementation's type is weakened.
"""
from pathlib import Path
import hashlib
import json
import prepare_registry_port_report as prerequisites
from validate_specification_boundary import bindings_ok

ROOT = Path(__file__).resolve().parent


def prepare():
    read = lambda name: json.loads((ROOT / name).read_text(encoding='utf-8'))
    report = read('STRUCTURAL_DATA_PORTS.json')
    assert bindings_ok(report) == 8
    native = report['native_audit']
    implementations = {binding['implementation'] for binding in report['bindings']}
    rows = {row['name']: dict(row) for row in native['declarations']}
    for binding in report['bindings']:
        rows[binding['implementation']]['dependencies'] = binding['implementation_type_dependencies']
    seen = set()

    def visit(name):
        if not name.startswith('ReducibleFlow.') or name in seen:
            return
        assert name in rows, name
        seen.add(name)
        for child in rows[name]['dependencies']:
            visit(child)

    for name in report['principal_roots']:
        visit(name)
    roots = report['principal_roots']
    main = dict(native, roots=roots,
        root_axioms=[row for row in native['root_axioms'] if row['name'] in roots],
        declarations=[row for name, row in rows.items() if name in seen])
    previous = read('structure_principal/PORT_DEPENDENCIES.json')
    pool = {row['name']: row for row in previous['declarations']}
    for index, row in enumerate(main['declarations']):
        if row['name'] in pool and row['name'] not in implementations:
            old = pool[row['name']]
            assert row['source_module'] == old['source_module'], row['name']
            if row['kind'] != old['kind']:
                assert row['name'] == 'ReducibleFlow.Statement.publication_structure_package'
                assert row['kind'] == 'other' and old['kind'] == 'theorem'
                assert 'theorem publication_structure_package' in (
                    ROOT / 'PublicationStructurePackages.lean').read_text(encoding='utf-8')
            assert set(row['dependencies']) <= set(old['dependencies']), row['name']
            main['declarations'][index] = old
    support = dict(previous, declarations=[row for row in previous['declarations']
                                           if row['name'] not in implementations])
    # sigmaListing is a completely constrained value port here, so its old
    # proof-only source prerequisites must not be reintroduced automatically.
    assert 'ReducibleFlow.Formal.sigmaListing' not in prerequisites.SOURCE_REQUIREMENTS
    result = prerequisites.augment(main, support)
    result['structural_data_port_derivation'] = dict(
        raw_Lean_report=False, bindings=report['bindings'],
        principal_roots=list(roots),
        full_original_native_support_audit_retained=True,
        all_eight_characterizations_are_explicit_principal_fields=True,
        inputs={name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in (
            'STRUCTURAL_DATA_PORTS.json', 'STRUCTURAL_DATA_CONSTRAINTS.json',
            'structure_principal/PORT_DEPENDENCIES.json')})
    return result


if __name__ == '__main__':
    output = ROOT / 'structural_ports'
    output.mkdir(exist_ok=True)
    report = prepare()
    (output / 'PORT_DEPENDENCIES.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    print('Prepared eight explicit record-data ports:', len(report['declarations']), 'native declarations')
