"""Keep the pre-inlining census conservative and non-mutating."""
import unittest
from measure_inline_opportunity import single_call_candidates


class InlineOpportunityTests(unittest.TestCase):
    def fixture(self):
        literals={'P.helper':dict(kind='def',text='def helper (x : Nat) : Nat := x+1\n'),
            'P.caller':dict(kind='def',text='def caller (x : Nat) : Nat := helper x\n')}
        rows={'P.helper':dict(dependencies=[]),'P.caller':dict(dependencies=['P.helper'])}
        return literals,rows

    def test_single_occurrence_helper_is_candidate(self):
        literals,rows=self.fixture()
        result=single_call_candidates(literals,rows,set())
        self.assertEqual([(row['helper'],row['caller']) for row in result],[('P.helper','P.caller')])

    def test_principal_root_is_never_removed(self):
        literals,rows=self.fixture()
        self.assertEqual(single_call_candidates(literals,rows,{'P.helper'}),[])

    def test_repeated_call_is_not_expanded(self):
        literals,rows=self.fixture()
        literals['P.caller']['text']='def caller x := helper x + helper x\n'
        self.assertEqual(single_call_candidates(literals,rows,set()),[])

    def test_public_proposition_caller_is_not_inlined(self):
        literals,rows=self.fixture()
        literals['P.caller']['kind']='theorem'
        self.assertEqual(single_call_candidates(literals,rows,set()),[])

    def test_recursive_helper_is_not_inlined(self):
        literals,rows=self.fixture()
        literals['P.helper']['text']='def helper x := helper x\n'
        self.assertEqual(single_call_candidates(literals,rows,set()),[])

    def test_multiple_caller_owners_are_not_inlined(self):
        literals,rows=self.fixture()
        literals['P.other']=dict(kind='def',text='def other x := helper x\n')
        rows['P.other']=dict(dependencies=['P.helper'])
        self.assertEqual(single_call_candidates(literals,rows,set()),[])


if __name__=='__main__':
    unittest.main()
