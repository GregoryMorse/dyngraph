"""Local-instance context is preserved without touching any data body."""
import unittest
from unittest.mock import patch
import build_program_interface_v9 as builder
from build_program_interface_v9 import ATTRIBUTE,retain_context
from proof_port_repairs import digest


class ScalarContextTests(unittest.TestCase):
    def test_body_and_binders_unchanged(self):
        source = 'module\n'+ATTRIBUTE+'\ndef example := 3\n'
        declaration = dict(context='variable {V : Type u}',text='def example := 3\n')
        before = declaration['text']
        self.assertEqual(retain_context(declaration,source),digest(before))
        self.assertEqual(declaration['text'],before)
        self.assertEqual(declaration['context'],'variable {V : Type u}\n'+ATTRIBUTE)

    def test_unjustified_attribute_rejected(self):
        with self.assertRaises(AssertionError):
            retain_context(dict(context='',text='def example := 3\n'),'module\n')

    def test_duplicate_source_attribute_rejected(self):
        with self.assertRaises(AssertionError):
            retain_context(dict(context='',text='def example := 3\n'),ATTRIBUTE+'\n'+ATTRIBUTE)

    def test_duplicate_context_rejected(self):
        with self.assertRaises(AssertionError):
            retain_context(dict(context=ATTRIBUTE,text='def example := 3\n'),ATTRIBUTE)

    def test_emitter_compatibility_alias_keeps_its_context(self):
        selected = {'ReducibleFlow.Statement.sShift':dict(context='',text='def sShift := 3\n')}
        with patch.object(builder,'previous_repairs',return_value=[]):
            builder.apply_repairs(selected,{}, {},None)
        self.assertEqual(selected['ReducibleFlow.Statement.sShift']['context'],'')


if __name__ == '__main__':
    unittest.main()
