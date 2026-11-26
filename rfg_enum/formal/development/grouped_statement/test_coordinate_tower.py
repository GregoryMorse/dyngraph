"""Literal whole-contract preservation guards for the tower coordinate change."""
import hashlib
import json
import re
import unittest
import build_coordinate_tower as build
import build_implementation_boundary as boundary


class CoordinateTowerTests(unittest.TestCase):
    def test_every_tower_clause_is_preserved_by_exact_name_transport(self):
        old=boundary.fields('TowerPopulationModels','TowerPopulationSpecification')
        new=boundary.fields('CoordinateTowerPopulationModels','CoordinateTowerPopulationSpecification')
        self.assertEqual(list(old),list(new))
        self.assertEqual(len(new),5)
        for name,body in old.items():
            self.assertEqual(new[name],build.replace_names(body))
        self.assertIn('TowerDepth code (2*vertices.elements.length+1)',new['arbitrary'])
        self.assertIn('(weight : (C → C → Prop) → Int)',new['weighted'])

    def test_only_one_of_24_nested_subjects_changes_coordinates(self):
        old=boundary.fields('ImplementationBoundaryModels','MathematicalStatisticsSpecification')
        new=boundary.fields('CoordinateStatisticsModels','CoordinateStatisticsSpecification')
        self.assertEqual(list(old),list(new))
        self.assertEqual(len(new),24)
        for name,body in old.items():
            self.assertEqual(new[name],body.replace('TowerPopulationSpecification','CoordinateTowerPopulationSpecification')
                if name=='physicalTowers' else body)

    def test_regeneration_and_all_input_hashes(self):
        manifest=json.loads((build.ROOT/'COORDINATE_TOWER_BUILD.json').read_text(encoding='utf-8'))
        for name,text in build.render().items():
            path=build.ROOT/(name+'.lean')
            self.assertEqual(path.read_bytes(),text.encode('utf-8'))
            self.assertEqual(manifest['outputs'][path.name],
                dict(sha256=hashlib.sha256(path.read_bytes()).hexdigest(),lines=len(text.splitlines())))
            self.assertTrue(text.startswith('module\n'))
            self.assertLessEqual(len(text.splitlines()),10000)
        for filename,digest in manifest['inputs'].items():
            self.assertEqual(hashlib.sha256((build.ROOT/filename).read_bytes()).hexdigest(),digest)

    def test_all_41_principal_roots_retained_with_one_package_rename(self):
        roots=lambda name: re.findall(r'ReducibleFlow\.(?:Statement|Formal)\.[\w.]+',
            (build.ROOT/(name+'.lean')).read_text(encoding='utf-8'))
        old,new=roots('InspectMathematicalPrincipal'),roots('InspectCoordinatePrincipal')
        self.assertEqual(len(new),41)
        self.assertEqual(new,[name.replace('.mathematical_statistics_package','.coordinate_statistics_package') for name in old])

    def test_decoder_is_literal_and_encoding_stays_on_proof_side(self):
        text=(build.ROOT/'CoordinateTowerModels.lean').read_text(encoding='utf-8')
        self.assertIn('Quotient.lift (fun raw => markedTowerPhysicalTreeRelation raw.val)',text)
        for forbidden in ('Classical.choose','MarkedTowerFinitePhysicalCodes','markedTowerFinitePhysicalCodesDecode'):
            self.assertNotIn(forbidden,text)
        self.assertIn('markedTowerPhysicalTreeRelation first.val = markedTowerPhysicalTreeRelation second.val',text)
        proof=(build.ROOT/'CoordinateTowerPopulationPackages.lean').read_text(encoding='utf-8')
        self.assertNotIn('tower_population_package',proof)
        self.assertEqual(proof.count('· exact h.localGrammar'),2)
        self.assertIsNone(re.search(r'\b(?:sorry|admit)\b',proof))


if __name__=='__main__':
    unittest.main()
