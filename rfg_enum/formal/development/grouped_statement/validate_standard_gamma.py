"""Source-bound validation of the standard determinant normalization.

Component acceptance, the full over-cap draft, and final release readiness
are deliberately separate. The initial native failure remains a failure.
"""
from pathlib import Path
import json
import re
from prepare_sigma_port_report import augment
from validate_cycle_stock_experiment import audit,read,sha
from validate_registry_scope import source_checks,limits_ok
from validate_scalar_degree import structure_body,source_input

ROOT = Path(__file__).resolve().parent
SMALL,FULL = ROOT/'standard_gamma',ROOT/'standard_statistics'
MODULES = ['StandardGammaDeterminantModels','StandardGammaDeterminantBridges',
    'StandardGammaDeterminantPackages','StandardStatisticsModels','StandardStatisticsPackages',
    'InspectStandardGamma','InspectStandardGammaEquivalence','InspectStandardStatistics']


def roots(module):
    return re.findall(r'ReducibleFlow\.(?:Statement|Formal)\.[\w.]+',
        (ROOT/(module+'.lean')).read_text(encoding='utf-8'))


def derived_port(directory,extra):
    paths = [directory/'STATEMENT_DEPENDENCIES.json',ROOT/'registry_scope_evidence/SUPPORT_DEPENDENCIES.json',
        *[ROOT/path for path in extra],ROOT/'prepare_sigma_port_report.py',ROOT/'prepare_registry_port_report.py']
    actual = read(directory/'PORT_DEPENDENCIES.json')
    assert actual['port_derivation'].pop('input_sha256')=={path.name:sha(path) for path in paths}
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
    for flag in ('computed_fields_erased','solution_sources_modified','independent_comparator_pass'):
        assert build['proof_port_protocol'][flag] is False
    assert build['proof_port_protocol']['omitted_audit_roots']==[]
    assert build['proof_port_protocol']['omitted_theorem_targets']==[]
    assert build['proof_port_protocol']['standard_determinant_import_only'] is True
    for relative,digest in build['inputs'].items():
        assert sha(source_input(relative))==digest,relative
    config = read(directory/'comparator.json')
    assert config['definition_names']==[]
    assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
    assert set(config['theorem_names'])==set(build['named_proposition_targets']) | set(build['proposition_only_compiler_auxiliaries'])
    assert len(config['theorem_names'])==build['theorem_targets']
    text = source.read_text(encoding='utf-8')
    assert 'public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic\n' in text
    assert 'electionT2PermutationWordSign' not in text and 'def gammaDeterminant ' not in text
    assert all(line.split()[-1].startswith(('Mathlib.','Init.'))
        for line in text.splitlines() if line.startswith('public import '))
    data = read(directory/'DATA_AUDIT.json')
    assert data['module']==stem+'Challenge' and data['no_computational_holes'] is True
    assert 'ReducibleFlow.Statement.standardGammaDeterminant' in data['checked_definitions']
    return dict(lines=build['lines'],bytes=build['bytes'],sha256=build['sha256'],
        targets=build['theorem_targets'],checked_computational_definitions=len(data['checked_definitions']),
        actual_data_hole_audit_pass=True,within_Challenge_caps=build['lines']<=1000 and build['bytes']<=102400)


def component():
    report = read(SMALL/'COMPARISON.json')
    assert report['success'] is True and report['whole_paper_complete'] is False
    assert report['clean_release_build'] is False
    assert report['cli_source_sha256']=='55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
    assert report['nanoda_sha256']=='8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
    assert report['verifier_sha256']==sha(ROOT/'verify_independent_interface_large_export.py')
    assert report['plan']==read(SMALL/'VERIFICATION_PLAN.json')
    assert report['plan']['compile_modules']==[]
    assert report['plan']['source_modules']==MODULES+['StatementDependencyAudit','IndependentChallengeAudit']
    protected = dict(report['protected_comparator'])
    kernels = protected.pop('external_kernels')
    assert len(kernels['nanoda'])==1 and kernels['nanoda'][0].endswith('/bin/nanoda_bin')
    assert protected==read(SMALL/'comparator.json')
    assert [row['executable'] for row in report['commands']]==['lean','lean','leanexport','leanexport','lake']
    assert all(row['exit_code']==0 and row['output_bytes']<=512*1024**2 for row in report['commands'])
    assert report['export_file_cap_bytes']==512*1024**2
    aliases = {'standard-gamma-comparator.json':SMALL/'comparator.json',
        'standard-gamma-build-report.json':SMALL/'BUILD_REPORT.json',
        'standard-gamma-plan.json':SMALL/'VERIFICATION_PLAN.json'}
    for filename,digest in report['sources'].items():
        assert sha(aliases.get(filename,SMALL/filename if (SMALL/filename).is_file() else ROOT/filename))==digest,filename
    receipt = read(SMALL/'DATA_AUDIT_RECEIPT.json')
    assert receipt['success'] is True and all(row['exit_code']==0 for row in receipt['commands'])
    assert receipt['challenge_sha256']==sha(SMALL/'StandardGammaChallenge.lean')
    assert receipt['comparison_sha256']==sha(SMALL/'COMPARISON.json')
    assert receipt['audit_source_sha256']==sha(ROOT/'IndependentChallengeAudit.lean')
    assert receipt['verifier_sha256']==sha(ROOT/'verify_challenge_audit.py')
    assert receipt['audit']==read(SMALL/'DATA_AUDIT.json')
    for item in (report,receipt):
        limits = item['limits']
        assert 0<int(item['memory_peak'])<=int(limits['memory.max'])<=8*1024**3
        assert limits['memory.swap.max']=='0' and 0<int(limits['pids.max'])<=64
    return dict(official_Comparator_Lean_NanoDa_pass=True)


def validate():
    paths = {module:ROOT/(module+'.lean') for module in MODULES}
    source_checks(read(SMALL/'INITIAL_COMPILATION_FAILURE.json'),MODULES[:1],paths,passed_prefix_only=True)
    source_checks(read(SMALL/'COMPILATION.json'),MODULES[1:],paths)
    for path in paths.values():
        text = path.read_text(encoding='utf-8')
        assert text.startswith('module\n') and len(text.splitlines())<=10000
        assert not re.search(r'\b(?:sorry|admit)\b',text)
    audit(read(SMALL/'STATEMENT_DEPENDENCIES.json'),roots('InspectStandardGamma'))
    audit(read(SMALL/'EQUIVALENCE_DEPENDENCIES.json'),roots('InspectStandardGammaEquivalence'))
    principal = roots('InspectStandardStatistics')
    assert len(principal)==36
    assert principal==[name.replace('.factored_statistics_package','.standard_statistics_package')
        .replace('.gamma_block_determinant','.standard_gamma_block_determinant')
        for name in roots('InspectFactoredStatistics')]
    audit(read(FULL/'STATEMENT_DEPENDENCIES.json'),principal)
    old = structure_body('FactoredStatisticsModels','FactoredStatisticsSpecification')
    new = structure_body('StandardStatisticsModels','StandardStatisticsSpecification')
    assert new==old.replace('determinant : GammaDeterminantSpecification','determinant : StandardGammaDeterminantSpecification')
    assert len(re.findall(r'^  \w+ :',new,re.M))==24
    old = structure_body('GammaDeterminantModels','GammaDeterminantSpecification')
    new = structure_body('StandardGammaDeterminantModels','StandardGammaDeterminantSpecification')
    normalize = lambda text:re.sub(r'\s+','',text)
    assert normalize(new)==normalize(old.replace('gammaDeterminant (finListing n)','standardGammaDeterminant'))
    sigma = 'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json'
    derived_port(SMALL,[sigma])
    derived_port(FULL,['registry_scope_evidence/PORT_PREREQUISITES.json',sigma])
    small = profile(SMALL,'StandardGamma')
    small.update(component())
    full = profile(FULL,'StandardStatistics')
    source_checks(read(FULL/'STANDALONE_COMPILATION.json'),['StandardStatisticsChallenge','InspectStandardStatisticsData'],
        {'StandardStatisticsChallenge':FULL/'StandardStatisticsChallenge.lean',
         'InspectStandardStatisticsData':ROOT/'InspectStandardStatisticsData.lean'})
    full.update(standalone_compilation_pass=True,official_Comparator_Lean_NanoDa_pass=False)
    dependency = read(SMALL/'DEPENDENCY_BUILD.json')
    assert dependency['success'] is True and dependency['completed_required']==dependency['total_modules']==1537
    assert dependency['mathlib_pin']=='c55e6e786f49471c72fbddbec5415808896aec1e'
    assert dependency['driver_sha256']==sha(ROOT/'build_determinant_mathlib.py')
    assert dependency['inventory_source_sha256']==sha(ROOT/'DeterminantMathlibInventory.lean')
    assert dependency['dependency_cache_bytes']<=3*1024**3 and dependency['workspace_bytes']<=12*1024**3
    assert 0<int(dependency['memory_peak'])<=int(dependency['limits']['memory.max'])<=8*1024**3
    assert dependency['limits']['memory.swap.max']=='0'
    baseline = read(ROOT/'factored_statistics/BUILD_REPORT.json')
    assert full['lines']<baseline['lines'] and full['bytes']<baseline['bytes']
    assert small['within_Challenge_caps'] and not full['within_Challenge_caps']
    return dict(all_matrix_determinant_identity_proved=True,all_three_determinant_clauses_preserved=True,
        identical_original_root_retained_excluded_caller_preserved=True,
        full_statistics_contract_equivalence_proved=True,all_24_fields_and_36_principal_claims_preserved=True,
        principal_name_changes=2,initial_failed_attempt_retained_as_failure=True,
        profiles=dict(component=small,statistics=full),audited_supporting_roots=5,
        previous_statistics_lines=baseline['lines'],previous_statistics_bytes=baseline['bytes'],
        statistics_line_reduction=baseline['lines']-full['lines'],statistics_byte_reduction=baseline['bytes']-full['bytes'],
        all_74_original_supporting_proofs_retained=True,computational_definition_holes=0,
        public_generators_or_OEIS_data_changed=False,promotes_current_registry_layout=False,
        whole_paper_complete=False,clean_release_build=False,release_root_migrated=False)


if __name__=='__main__':
    result = validate()
    (FULL/'VALIDATION.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result,indent=2))
