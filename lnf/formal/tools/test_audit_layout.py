"""Regression controls for complete selectors and strict axiom-output parsing."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import json
import re
from audit_layout import (audit_paths, audit_roots, parse_axiom_audit, malformed_selectors,
                          valid_root, theorem_names, frozen_witness_roots, alias_targets, HERE)

ALLOWED={'propext','Classical.choice','Quot.sound'}
class AuditLayoutTests(unittest.TestCase):
    def test_complete_audit(self):
        # Receipt-checked, not a stale constant: audit_paths() verifies every part hash, the
        # wrapper and alias hashes, the selector count and the ordered-selector digest.
        receipt=json.loads((HERE/'LNF/AUDIT_SPLIT.json').read_text(encoding='utf-8'))
        paths=audit_paths()
        self.assertEqual(len(paths),len(receipt['parts']))
        roots=audit_roots()
        self.assertEqual(len(roots),receipt['selector_count'])
        self.assertEqual(len(set(roots)),len(roots))
        # Preservation floor: the 2026-11-13 audit parsed 13,092 well-formed selectors and the
        # three split command lines add 7; selectors are only ever appended.
        self.assertGreaterEqual(len(roots),13099)
        for path in paths:
            self.assertEqual(malformed_selectors((HERE/path).read_text(encoding='utf-8')),[],path)
        self.assertIn("LNF.Irreducible.entries_exact'",roots)
        self.assertIn("LNF.Irreducible.straddle_a'",roots)
        self.assertIn("LNF.Evidence.interleaved_suite_operations",roots)
    def test_frozen_witness_preserved(self):
        # The frozen baseline witness matches its receipt byte for byte and every one of its
        # selectors is still an active selector.
        frozen=frozen_witness_roots()
        self.assertEqual(len(frozen),9974)
        self.assertEqual(set(frozen)-set(audit_roots()),set())
    def test_claim_roots_registered(self):
        claims=json.loads((HERE/'claims.json').read_text(encoding='utf-8'))
        roots=set(audit_roots())
        for row in claims['claims']:
            for root in row['proof_roots']:
                self.assertTrue(valid_root(root),(row['id'],root))
                self.assertIn(root,roots,row['id'])
    def test_aliases_resolve(self):
        aliases=alias_targets()
        self.assertEqual(aliases['anc_cmp'],'LNF.Irreducible.anc_cmp')
        self.assertTrue(all(valid_root(a) and valid_root(b) for a,b in aliases.items()))
    def test_malformed_selector_rejected(self):
        self.assertEqual(malformed_selectors('#print axioms LNF.A.x y\n'),['#print axioms LNF.A.x y'])
        self.assertEqual(malformed_selectors('#print axioms\n'),['#print axioms'])
        self.assertEqual(malformed_selectors("#print axioms LNF.A.x'\n#print axioms anc_cmp\n"),[])
        self.assertFalse(valid_root('LNF.Evidence.real_cfg_sample self_loop_free_classes'))
        self.assertTrue(valid_root('LNF.Irreducible.Sgl.h₁'))
    def test_section_aware_names(self):
        code=('namespace A\nsection\ntheorem x : True := trivial\nend\ntheorem y : True := trivial\n'
              'noncomputable section\nend\nnamespace B\ntheorem z : True := trivial\nend B\nend A\n'
              'theorem _root_.w : True := trivial\nprivate theorem p : True := trivial\n')
        self.assertEqual(theorem_names(code),['A.x','A.y','A.B.z','w'])
    def test_allowed_axioms(self):
        self.assertEqual(parse_axiom_audit("'x' depends on axioms: [propext, Classical.choice]\n",['x'],ALLOWED),
                         {'x':['Classical.choice','propext']})
    def test_complete_identifier(self):
        self.assertEqual(parse_axiom_audit("'x′' does not depend on any axioms\n",['x′'],ALLOWED),{'x′':[]})
    def test_unicode_custom_axiom_rejected(self):
        with self.assertRaises(ValueError):
            parse_axiom_audit("'x' depends on axioms: [κακό]\n",['x'],ALLOWED)
    def test_missing_rejected(self):
        with self.assertRaises(ValueError):
            parse_axiom_audit('', ['x'],ALLOWED)
    def test_ambiguous_rejected(self):
        with self.assertRaises(ValueError):
            parse_axiom_audit("'x' does not depend on any axioms\n'x' depends on axioms: [propext]\n",['x'],ALLOWED)
    def test_duplicate_selector_rejected(self):
        with self.assertRaises(ValueError):
            parse_axiom_audit('', ['x','x'],ALLOWED)

if __name__=='__main__':
    unittest.main()
