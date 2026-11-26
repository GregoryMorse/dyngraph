"""Positive and tampering controls using the actual typed port reports."""
from copy import deepcopy
from pathlib import Path
import json
import hashlib
import sys
import unittest

from specified_port_dependencies import audit_port_dependencies, dependency_order, S, F
from rebalanced_source_inventory import source_declarations

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / 'rebalanced_companions/evidence'


def read(name):
    return json.loads((EVIDENCE / name).read_text(encoding='utf-8'))


class DependencyAuditTests(unittest.TestCase):
    def setUp(self):
        self.data = read('rebalanced_arithmetic_data.json')
        self.bindings = read('arithmetic_record_port.json')['bindings']

    def check_rejected(self, mutate):
        data, bindings = deepcopy(self.data), deepcopy(self.bindings)
        mutate(data, bindings)
        with self.assertRaises((ValueError, KeyError)):
            audit_port_dependencies('arithmetic', data, bindings)

    def test_actual_three_interfaces(self):
        for subject, report in [('rooted', None), ('structure', 'rebalanced_structure_ports.json'),
                                ('arithmetic', 'arithmetic_record_port.json')]:
            bindings = read(report)['bindings'] if report else []
            result = audit_port_dependencies(subject, read('rebalanced_' + subject + '_data.json'), bindings)
            self.assertEqual(len(result['vertices']), {'rooted': 0, 'structure': 10, 'arithmetic': 6}[subject])

    def test_late_arithmetic_namespace_is_inventoried(self):
        source = (ROOT / 'arithmetic_theory/PublicationArithmeticChallenge.lean').read_text(encoding='utf-8')
        declarations = source_declarations(source)
        self.assertEqual(declarations[S + 'arithmetic_carrier_package'], 'theorem')
        self.assertEqual(declarations[S + 'ArithmeticCarrierSpecification'], 'structure')
        self.assertEqual(declarations[S + 'PublicationArithmetic'], 'structure')
        self.assertEqual(declarations[S + 'publicationArithmetic'], 'def')
        self.assertEqual(declarations[S + 'finitePartitionBlock'], 'instance')

    def test_missing_binding(self):
        self.check_rejected(lambda data, bindings: bindings.pop())

    def test_duplicate_binding(self):
        self.check_rejected(lambda data, bindings: bindings.append(deepcopy(bindings[0])))

    def test_self_reference(self):
        self.check_rejected(lambda data, bindings: bindings[0]['specification_closure']['declarations'].append(
            {'name': bindings[0]['implementation']}))

    def test_cycle_in_actual_ports(self):
        def mutate(data, bindings):
            leaf = next(row for row in bindings if row['implementation'] == F + 'finListing')
            leaf['specification_closure']['declarations'].append({'name': S + 'publicationArithmetic'})
        self.check_rejected(mutate)

    def test_cycle_rejected_before_shape_policy(self):
        with self.assertRaisesRegex(ValueError, 'Cyclic'):
            dependency_order({'first': ['second'], 'second': ['first']})

    def test_unknown_dependency_node(self):
        with self.assertRaisesRegex(ValueError, 'Unknown'):
            dependency_order({'first': ['missing']})

    def test_unchecked_uniqueness(self):
        self.check_rejected(lambda data, bindings: bindings[0].update(typed_satisfaction_and_uniqueness_checked=False))

    def test_unregistered_hole(self):
        self.check_rejected(lambda data, bindings: data['registered_complete_value_holes'].append('Unspecified.value'))

    def test_concrete_carrier_reclassified_as_hole(self):
        def mutate(data, bindings):
            data['registered_complete_value_holes'].append(data['registered_concrete_records'].pop())
        self.check_rejected(mutate)

    def test_removed_dependency_not_silently_accepted(self):
        def mutate(data, bindings):
            record = next(row for row in bindings if row['implementation'] == S + 'publicationArithmetic')
            record['specification_closure']['declarations'] = [row for row in
                record['specification_closure']['declarations'] if row['name'] != F + 'finListing']
        self.check_rejected(mutate)


if __name__ == '__main__':
    program = unittest.main(exit=False)
    result = program.result
    paths = [ROOT / name for name in ('specified_port_dependencies.py',
        'rebalanced_source_inventory.py', 'test_specified_port_dependencies.py')]
    paths += [EVIDENCE / name for name in ('rebalanced_rooted_data.json',
        'rebalanced_structure_data.json', 'rebalanced_arithmetic_data.json',
        'rebalanced_structure_ports.json', 'arithmetic_record_port.json')]
    report = dict(success=result.wasSuccessful(), tests_run=result.testsRun,
        failures=len(result.failures), errors=len(result.errors),
        source_and_input_sha256={path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in paths},
        scope='Dependency/source-inventory bookkeeping controls; not a substitute for Lean or either kernel.')
    (ROOT / 'SPECIFIED_PORT_DEPENDENCY_TESTS.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    sys.exit(0 if result.wasSuccessful() else 1)
