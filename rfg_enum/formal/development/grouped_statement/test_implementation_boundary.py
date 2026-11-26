"""Literal source/scope guards for the authorized implementation-law split."""
import hashlib
import json
import re
import unittest
import build_implementation_boundary as boundary


class ImplementationBoundaryTests(unittest.TestCase):
    def test_exact_authorized_nine_laws(self):
        actual = {name:row[4] for name,row in boundary.PARTITIONS.items()}
        self.assertEqual(actual,dict(layerSieve=['sourceRows'],plainTransfer=['recurrence','fuel','smaller'],
            refinedTransfer=['recurrence','fuel','smaller'],recursiveLevels=['fuel'],closedTowers=['fuel']))
        self.assertEqual(sum(map(len,actual.values())),9)

    def test_every_original_field_retained_literally_on_exactly_one_side(self):
        for _,(module,old,new,support,moved,_) in boundary.PARTITIONS.items():
            original = boundary.fields(module,old)
            principal = boundary.fields('ImplementationBoundaryModels',new)
            if new in ('MathematicalPlainSpecification','MathematicalRefinedSpecification'):
                self.assertTrue({'initial','successor'}<=principal.keys())
                principal = {name:text for name,text in principal.items() if name not in ('initial','successor')}
            helpers = boundary.fields('ImplementationBoundarySupportModels',support)
            self.assertFalse(principal.keys() & helpers.keys())
            self.assertEqual(principal.keys() | helpers.keys(),original.keys())
            for name,text in original.items():
                self.assertEqual((helpers if name in moved else principal)[name],text)

    def test_all_mathematical_recurrences_preserved(self):
        for field,(_,_,new,_,_,_) in boundary.PARTITIONS.items():
            if field in boundary.ITERATION_FIELDS:
                self.assertTrue({'initial','successor'}<=boundary.fields('ImplementationBoundaryModels',new).keys())
            elif field!='layerSieve':
                self.assertIn('recurrence',boundary.fields('ImplementationBoundaryModels',new))

    def test_graph_named_count_and_physical_rank_claims_not_demoted(self):
        recursive = boundary.fields('ImplementationBoundaryModels','MathematicalRecursiveSpecification')
        self.assertTrue({'smaller','invalid','graph','named','root','orbit_positive','exact_division'}<=recursive.keys())
        tower = boundary.fields('ImplementationBoundaryModels','MathematicalClosedTowerSpecification')
        self.assertTrue({'smaller','returned','core','rootDivisible'}<=tower.keys())

    def test_all_24_principal_subjects_retained(self):
        original = boundary.fields('StandardStatisticsModels','StandardStatisticsSpecification')
        principal = boundary.fields('ImplementationBoundaryModels','MathematicalStatisticsSpecification')
        self.assertEqual(list(principal),list(original))
        self.assertEqual(len(principal),24)
        for name,text in original.items():
            if name in boundary.PARTITIONS:
                _,old,new,_,_,_ = boundary.PARTITIONS[name]
                text = text.replace(old,new)
            self.assertEqual(principal[name],text)

    def test_generator_is_exactly_reproducible_without_changing_originals(self):
        outputs,_ = boundary.render()
        report = json.loads((boundary.ROOT/'IMPLEMENTATION_BOUNDARY_BUILD.json').read_text(encoding='utf-8'))
        for name,text in outputs.items():
            path = boundary.ROOT/(name+'.lean')
            self.assertEqual(path.read_bytes(),text.encode('utf-8'))
            self.assertEqual(report['outputs'][path.name]['sha256'],hashlib.sha256(path.read_bytes()).hexdigest())
            self.assertTrue(text.startswith('module\n'))
            self.assertLessEqual(len(text.splitlines()),10000)
            self.assertIsNone(re.search(r'\b(?:sorry|admit)\b',text))
        for name,digest in report['inputs'].items():
            self.assertEqual(hashlib.sha256((boundary.ROOT/name).read_bytes()).hexdigest(),digest)

    def test_conjunction_reconstruction_does_not_import_the_already_true_result(self):
        text = (boundary.ROOT/'ImplementationBoundaryPackages.lean').read_text(encoding='utf-8')
        reconstruction = text.split('theorem implementation_boundary_full',1)[1].split('theorem mathematical_statistics_package',1)[0]
        self.assertNotIn('standard_statistics_package',reconstruction)
        self.assertIn('MathematicalStatisticsSpecification.{u,v,w} ∧ StatisticsImplementationLaws.{u,v}',reconstruction)
        self.assertIn('rintro ⟨principal, support⟩',reconstruction)

    def test_existing_36_principal_roots_have_exactly_one_package_name_change(self):
        extract = lambda name:re.findall(r'ReducibleFlow\.(?:Statement|Formal)\.[\w.]+',
            (boundary.ROOT/(name+'.lean')).read_text(encoding='utf-8'))
        before = extract('InspectStandardStatistics')
        after = extract('InspectMathematicalStatistics')
        self.assertEqual(len(after),36)
        self.assertEqual(after,[name.replace('.standard_statistics_package','.mathematical_statistics_package') for name in before])

    def test_combined_union_preserves_all_41_prior_principal_roots(self):
        import validate_mathematical_principal as combined
        before = combined.roots('InspectRegistryPrincipal')
        after = combined.roots('InspectMathematicalPrincipal')
        self.assertEqual(len(after),41)
        self.assertEqual(after,[combined.RENAMED.get(name,name) for name in before])
        self.assertTrue(set(combined.roots('InspectMathematicalStatistics'))<=set(after))


if __name__=='__main__':
    unittest.main()
