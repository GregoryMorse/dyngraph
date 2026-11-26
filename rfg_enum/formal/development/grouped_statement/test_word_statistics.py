"""Exact source-preservation and regeneration guards for the word candidate."""
import hashlib
import json
import re
import unittest
import build_word_statistics as build
import build_implementation_boundary as boundary


class WordStatisticsTests(unittest.TestCase):
    def test_every_principal_field_is_preserved(self):
        old = boundary.fields('ImplementationBoundaryModels','MathematicalStatisticsSpecification')
        new = boundary.fields('WordStatisticsModels','WordStatisticsSpecification')
        self.assertEqual(list(old),list(new))
        self.assertEqual(len(new),24)
        for name,body in old.items():
            self.assertEqual(new[name],body.replace('CompiledSomeElectionSpecification','WordSomeElectionSpecification')
                if name=='someProducer' else body)

    def test_all_five_producer_clauses_preserved(self):
        old = boundary.fields('SomeElectionCompilerModels','CompiledSomeElectionSpecification')
        new = boundary.fields('WordSomeElectionModels','WordSomeElectionSpecification')
        self.assertEqual(list(old),list(new))
        self.assertEqual(len(new),5)
        normalize = lambda text: re.sub(r'\s+','',text)
        names = dict(gammaCompiler='gammaWordCompiler', compiledSomePrimitive='wordSomePrimitive',
            compiledSomeElectionFixed='wordSomeElectionFixed', compiledSomeElectionNumerator='wordSomeElectionNumerator')
        for field,body in old.items():
            for original,replacement in names.items():
                body = body.replace(original,replacement)
            self.assertEqual(normalize(new[field]),normalize(body))

    def test_generated_source_and_hashes_are_reproducible(self):
        outputs,renames = build.render()
        manifest = json.loads((build.ROOT/'WORD_STATISTICS_REWRITE.json').read_text(encoding='utf-8'))
        self.assertEqual(renames,manifest['principal_root_name_crosswalk'])
        for name,text in outputs.items():
            path = build.ROOT/(name+'.lean')
            self.assertEqual(path.read_bytes(),text.encode('utf-8'))
            self.assertEqual(manifest['outputs'][path.name]['sha256'],hashlib.sha256(path.read_bytes()).hexdigest())
            self.assertTrue(text.startswith('module\n'))
            self.assertLessEqual(len(text.splitlines()),10000)
        for filename,digest in manifest['inputs'].items():
            self.assertEqual(hashlib.sha256((build.ROOT/filename).read_bytes()).hexdigest(),digest)

    def test_algorithm_not_claimed_equal_outside_original_domain(self):
        manifest = json.loads((build.ROOT/'WORD_STATISTICS_REWRITE.json').read_text(encoding='utf-8'))
        self.assertEqual(manifest['exact_algorithm_agreement_domain'],'GammaWordValid')
        self.assertIs(manifest['invalid_input_algorithm_agreement_claimed'],False)
        self.assertIs(manifest['original_implementation_unfold_law_retained_in_support'],True)
        text = (build.ROOT/'InspectWordGammaSupport.lean').read_text(encoding='utf-8')
        self.assertIn('ReducibleFlow.Statement.gamma_compiler_equation\n',text)
        self.assertIn('ReducibleFlow.Statement.word_statistics_specification_iff,',text)

    def test_new_arithmetic_does_not_reference_a_census_or_action(self):
        for module in ('GammaWordCompilerModels','GammaWordDeterminantModels'):
            text = (build.ROOT/(module+'.lean')).read_text(encoding='utf-8')
            for forbidden in ('gammaNumericCensus','gammaPhysicalCensus','cyclicAtlasPermutation','gammaTreeSum'):
                self.assertNotIn(forbidden,text)
            self.assertIsNone(re.search(r'\b(?:sorry|admit)\b',text))
        compiler = (build.ROOT/'GammaWordCompilerModels.lean').read_text(encoding='utf-8')
        self.assertIn('next.length < word.length',compiler)
        self.assertIn('termination_by word.length',compiler)


if __name__=='__main__':
    unittest.main()
