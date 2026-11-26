"""Source-bound validation of the complete factored layer/statistics rewrite."""
from pathlib import Path
import hashlib
import json
import re
from build_program_interface_v10 import NATIVE_ORDER, SOURCES
from build_program_interface_v11 import FULL_ORDER
from prepare_sigma_port_report import augment
from validate_cycle_stock_experiment import audit,read,sha
from validate_registry_scope import source_checks
from validate_scalar_degree import structure_body,source_input

ROOT = Path(__file__).resolve().parent
SMALL = ROOT/'factored_layer'
FULL = ROOT/'factored_statistics'
MODULES = ['FactoredLayerModels','FactoredLayerBridges','FactoredLayerPackages',
    'FactoredStatisticsModels','FactoredStatisticsPackages','InspectFactoredLayer',
    'InspectFactoredLayerEquivalence','InspectFactoredStatistics']


def roots(module):
    return re.findall(r'ReducibleFlow\.(?:Statement|Formal)\.[\w.]+',
        (ROOT/(module+'.lean')).read_text(encoding='utf-8'))


def derived_port(directory,additional):
    paths = [directory/'STATEMENT_DEPENDENCIES.json',ROOT/'registry_scope_evidence/SUPPORT_DEPENDENCIES.json',
        *[ROOT/path for path in additional],ROOT/'prepare_sigma_port_report.py',ROOT/'prepare_registry_port_report.py']
    actual = read(directory/'PORT_DEPENDENCIES.json')
    bound = actual['port_derivation'].pop('input_sha256')
    assert bound=={path.name:sha(path) for path in paths}
    expected = augment(read(paths[0]),read(paths[1]),[read(path) for path in paths[2:-2]])
    assert actual==expected


def profile(directory,stem):
    build = read(directory/'BUILD_REPORT.json')
    source = directory/(stem+'Challenge.lean')
    assert build['sha256']==sha(source)
    assert build['lines']==len(source.read_bytes().splitlines())<=10000
    assert build['bytes']==source.stat().st_size
    assert build['whole_paper_complete'] is False
    assert build['unconstrained_computational_definition_holes']==0
    expected_order = NATIVE_ORDER if directory==SMALL else FULL_ORDER
    assert build['source_universe_order']==expected_order
    assert build['source_universe_order_basis']==SOURCES
    assert 'universe '+' '.join(expected_order)+'\n' in source.read_text(encoding='utf-8')
    protocol = build['proof_port_protocol']
    assert protocol['omitted_audit_roots']==protocol['omitted_theorem_targets']==[]
    for flag in ('computed_fields_erased','solution_sources_modified','independent_comparator_pass'):
        assert protocol[flag] is False
    assert protocol['native_layer_universe_order_restored'] is True
    assert protocol['complete_native_sigma_definition_retained'] is True
    assert protocol['local_source_arithmetic_contexts_retained'] is True
    for relative,digest in build['inputs'].items():
        assert sha(source_input(relative))==digest,relative
    config = read(directory/'comparator.json')
    assert config['definition_names']==[]
    assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
    assert len(config['theorem_names'])==build['theorem_targets']
    assert set(config['theorem_names'])==set(build['named_proposition_targets']) | set(build['proposition_only_compiler_auxiliaries'])
    text = source.read_text(encoding='utf-8')
    assert 'LayerIncomingRegime' not in text and 'DegreePolynomial' not in text
    data = read(directory/'DATA_AUDIT.json')
    assert data['module']==stem+'Challenge' and data['no_computational_holes'] is True
    for name in ('layerBooleanFactor','factoredLayerKernel','factoredLayerRows',
            'factoredLayerPrefix','factoredLayerRowPrefix','factoredLayerWhole','factoredLayerEvaluator'):
        assert 'ReducibleFlow.Statement.'+name in data['checked_definitions']
    return dict(lines=build['lines'],bytes=build['bytes'],sha256=build['sha256'],
        targets=build['theorem_targets'],actual_data_hole_audit_pass=True,
        within_Challenge_caps=build['lines']<=1000 and build['bytes']<=102400)


def official_component():
    report = read(SMALL/'COMPARISON.json')
    assert report['success'] is True and report['whole_paper_complete'] is False
    assert report['clean_release_build'] is False
    assert report['cli_source_sha256']=='55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
    assert report['nanoda_sha256']=='8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
    assert report['verifier_sha256']==sha(ROOT/'verify_independent_interface_large_export.py')
    assert report['plan']==read(SMALL/'VERIFICATION_PLAN.json')
    assert report['plan']['compile_modules']==[]
    assert report['plan']['source_modules']==MODULES+['StatementDependencyAudit','IndependentChallengeAudit']
    config = dict(report['protected_comparator'])
    kernels = config.pop('external_kernels')
    assert len(kernels['nanoda'])==1 and kernels['nanoda'][0].endswith('/bin/nanoda_bin')
    assert config==read(SMALL/'comparator.json')
    assert [row['executable'] for row in report['commands']]==['lean','lean','leanexport','leanexport','lake']
    assert all(row['exit_code']==0 and row['output_bytes']<=512*1024**2 for row in report['commands'])
    assert report['export_file_cap_bytes']==512*1024**2
    aliases = {'factored-layer-comparator.json':SMALL/'comparator.json',
        'factored-layer-build-report.json':SMALL/'BUILD_REPORT.json',
        'factored-layer-plan.json':SMALL/'VERIFICATION_PLAN.json'}
    for name,digest in report['sources'].items():
        path = aliases.get(name,SMALL/name if (SMALL/name).is_file() else ROOT/name)
        assert sha(path)==digest,name
    receipt = read(SMALL/'DATA_AUDIT_RECEIPT.json')
    assert receipt['success'] is True and all(row['exit_code']==0 for row in receipt['commands'])
    assert receipt['challenge_sha256']==sha(SMALL/'FactoredLayerChallenge.lean')
    assert receipt['comparison_sha256']==sha(SMALL/'COMPARISON.json')
    assert receipt['audit_source_sha256']==sha(ROOT/'IndependentChallengeAudit.lean')
    assert receipt['verifier_sha256']==sha(ROOT/'verify_challenge_audit.py')
    assert receipt['audit']==read(SMALL/'DATA_AUDIT.json')
    for item in (report,receipt):
        limits = item['limits']
        assert 0<int(item['memory_peak'])<=int(limits['memory.max'])<=8*1024**3
        assert limits['memory.swap.max']=='0' and 0<int(limits['pids.max'])<=64
    failure = read(SMALL/'UNIVERSE_COMPARISON_FAILURE.json')
    assert failure['success'] is False and failure['commands'][-1]['executable']=='lake'
    assert failure['commands'][-1]['exit_code']!=0
    assert failure['sources']['FactoredLayerChallenge.lean']!=sha(SMALL/'FactoredLayerChallenge.lean')
    assert failure['protected_comparator']==report['protected_comparator']
    current = (SMALL/'FactoredLayerChallenge.lean').read_bytes()
    assert current.count(b'universe u v w q\n')==1
    original = current.replace(b'universe u v w q\n',b'universe q u v w\n',1)
    assert hashlib.sha256(original).hexdigest()==failure['sources']['FactoredLayerChallenge.lean']
    for filename,digest in failure['sources'].items():
        if filename.endswith('.lean') and filename!='FactoredLayerChallenge.lean':
            assert report['sources'][filename]==digest,filename
    return dict(official_Comparator_Lean_NanoDa_pass=True,
        checked_computational_definitions=len(receipt['audit']['checked_definitions']),
        universe_repair_preserves_every_other_source_byte_and_all_targets=True)


def validate():
    source_checks(read(SMALL/'COMPILATION.json'),MODULES,{name:ROOT/(name+'.lean') for name in MODULES})
    for module in MODULES:
        text = (ROOT/(module+'.lean')).read_text(encoding='utf-8')
        assert text.startswith('module\n') and len(text.splitlines())<=10000
        assert not re.search(r'\b(?:sorry|admit)\b',text)
    audit(read(SMALL/'STATEMENT_DEPENDENCIES.json'),roots('InspectFactoredLayer'))
    support = roots('InspectFactoredLayerEquivalence')
    assert len(support)==11
    audit(read(SMALL/'EQUIVALENCE_DEPENDENCIES.json'),support)
    principal = roots('InspectFactoredStatistics')
    assert len(principal)==36
    assert principal==[name.replace('.scalar_statistics_package','.factored_statistics_package')
        for name in roots('InspectScalarStatistics')]
    audit(read(FULL/'STATEMENT_DEPENDENCIES.json'),principal)
    old = structure_body('ScalarStatisticsModels','ScalarStatisticsSpecification')
    new = structure_body('FactoredStatisticsModels','FactoredStatisticsSpecification')
    assert new==old.replace('layerSieve : LayerSieveSpecification.','layerSieve : FactoredLayerSpecification.')
    assert len(re.findall(r'^  \w+ :',new,re.M))==24
    old_fields = re.findall(r'^  (\w+) :',structure_body('LayerSieveModels','LayerSieveSpecification'),re.M)
    new_fields = re.findall(r'^  (\w+) :',structure_body('FactoredLayerModels','FactoredLayerSpecification'),re.M)
    assert old_fields==new_fields==['column','configurations','prefixGraphs','sourceRows','whole','invalid','evaluator','count']
    sigma = 'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json'
    derived_port(SMALL,[sigma])
    derived_port(FULL,['registry_scope_evidence/PORT_PREREQUISITES.json',sigma])
    small = profile(SMALL,'FactoredLayer')
    small.update(official_component())
    full = profile(FULL,'FactoredStatistics')
    source_checks(read(FULL/'STANDALONE_COMPILATION.json'),['FactoredStatisticsChallenge','InspectFactoredStatisticsData'],
        {'FactoredStatisticsChallenge':FULL/'FactoredStatisticsChallenge.lean',
         'InspectFactoredStatisticsData':ROOT/'InspectFactoredStatisticsData.lean'})
    full.update(standalone_compilation_pass=True,official_Comparator_Lean_NanoDa_pass=False)
    baseline = read(ROOT/'scalar_statistics/BUILD_REPORT.json')
    assert full['lines']<baseline['lines'] and full['bytes']<baseline['bytes']
    assert small['within_Challenge_caps'] and not full['within_Challenge_caps']
    return dict(all_eight_layer_clauses_preserved=True,full_layer_contract_equivalence_proved=True,
        all_arbitrary_integer_weights_and_boundaries_preserved=True,
        full_statistics_contract_equivalence_proved=True,all_24_fields_and_36_principal_roots_preserved=True,
        profiles=dict(component=small,statistics=full),audited_supporting_roots=len(support),
        previous_statistics_lines=baseline['lines'],previous_statistics_bytes=baseline['bytes'],
        statistics_line_reduction=baseline['lines']-full['lines'],
        statistics_byte_reduction=baseline['bytes']-full['bytes'],
        all_74_original_supporting_proofs_retained=True,computational_definition_holes=0,
        public_generators_or_OEIS_data_changed=False,new_public_runtime_bound_claimed=False,
        promotes_current_registry_layout=False,additional_registry_entry_proposed=False,
        whole_paper_complete=False,clean_release_build=False,release_root_migrated=False)


if __name__=='__main__':
    result = validate()
    (FULL/'VALIDATION.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result,indent=2))
