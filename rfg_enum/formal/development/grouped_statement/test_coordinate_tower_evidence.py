"""In-memory negative controls; source and receipt files stay untouched."""
import copy
import unittest
from unittest.mock import patch
import validate_coordinate_tower as check


class CoordinateEvidenceTests(unittest.TestCase):
    def rejected(self,path,change):
        original=check.read
        def altered(target):
            value=original(target)
            if target==path:
                value=copy.deepcopy(value)
                change(value)
            return value
        with patch.object(check,'read',side_effect=altered),self.assertRaises(AssertionError):
            check.validate()

    def test_stale_chart_bridge_hash(self):
        self.rejected(check.DIRECTORY/'FOUNDATION_COMPILATION.json',
            lambda report: report['checks'][1].update(sha256='0'*64))

    def test_task_swap_is_rejected(self):
        self.rejected(check.DIRECTORY/'COMPILATION.json',
            lambda report: report['limits'].update({'memory.swap.max':'1'}))

    def test_missing_principal_root_is_rejected(self):
        self.rejected(check.DIRECTORY/'STATEMENT_DEPENDENCIES.json',lambda report: report['roots'].pop())

    def test_forbidden_axiom_is_rejected(self):
        self.rejected(check.DIRECTORY/'SUPPORT_DEPENDENCIES.json',
            lambda report: report['root_axioms'][0]['axioms'].append('sorryAx'))

    def test_old_fuel_chart_leak_is_rejected(self):
        self.rejected(check.DIRECTORY/'DATA_AUDIT.json',
            lambda report: report['checked_definitions'].append('ReducibleFlow.Formal.MarkedTowerFinitePhysicalCodes'))

    def test_false_completed_obligation_is_rejected(self):
        self.rejected(check.ROOT.parent.parent/'proof_map.json',
            lambda report: next(iter(report.values())).update(status='open'))


if __name__=='__main__':
    unittest.main()
