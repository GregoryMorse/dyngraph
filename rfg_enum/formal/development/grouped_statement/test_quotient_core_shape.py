"""Protect exact coordinates and all eight-plus-four core conclusions."""
from pathlib import Path
import json
import re
import unittest

ROOT = Path(__file__).resolve().parent


def fields(filename, name):
    source = (ROOT/filename).read_text(encoding='utf-8')
    rest = source.split('structure '+name, 1)[1]
    rest = rest.split('\nend ', 1)[0]
    rest = re.split(r'\n(?:structure|def|theorem|abbrev) ', rest, maxsplit=1)[0]
    return re.findall(r'(?m)^  (\w+) :(?!=)', rest)


class QuotientCoreShapeTests(unittest.TestCase):
    def test_coordinates_are_fully_pinned(self):
        self.assertEqual(fields('QuotientCoreModels.lean', 'QuotientCoreCoordinates'),
            ['onto', 'fibers', 'edges', 'header', 'marks'])

    def test_all_eight_geometry_conclusions_remain(self):
        old = fields('CoreCountingModels.lean', 'CoreCountingSpecification')
        new = fields('QuotientCoreModels.lean', 'QuotientCoreGeometryLaw')
        self.assertEqual(len(old), 12)
        self.assertEqual(new, old[:8])

    def test_existence_and_all_four_counts_remain(self):
        old = fields('CoreCountingModels.lean', 'CoreCountingSpecification')
        new = fields('QuotientCoreModels.lean', 'QuotientCoreCountingSpecification')
        self.assertEqual(new[:2], ['existsCore', 'geometry'])
        self.assertEqual(new[2:], old[8:])

    def test_all_twenty_four_subject_fields_remain(self):
        self.assertEqual(fields('QuotientStatisticsModels.lean', 'QuotientStatisticsSpecification'),
            fields('StatisticsElectionModels.lean', 'StatisticsElectionSpecification'))

    def test_all_main_audit_roots_retained(self):
        def roots(filename):
            source = (ROOT/filename).read_text(encoding='utf-8')
            block = source.split('#audit_statement [', 1)[1].split('] to ', 1)[0]
            return re.findall(r'ReducibleFlow\.(?:Formal|Statement)\.[\w.]+', block)
        plan = json.loads((ROOT/'POPULATION_SPECIALIZATION.json').read_text(encoding='utf-8'))
        expected = []
        for name in roots('InspectNormalizedStatistics.lean'):
            prefix, tail = name.rsplit('.', 1)
            expected.append(prefix+'.'+plan['declaration_renaming'].get(tail, tail))
        self.assertEqual(roots('InspectPopulationStatistics.lean'), expected)
        expected = [name.replace('population_normalized_statistics_package',
            'quotient_statistics_package') for name in expected]
        self.assertEqual(roots('InspectQuotientStatistics.lean'), expected)


if __name__ == '__main__':
    unittest.main()
