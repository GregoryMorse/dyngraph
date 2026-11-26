"""Validate the complete word-compiler candidate without promoting it.

The implementation unfold-law replacement is explicit, the old law remains
audited, and algorithm equality is claimed only on the entire original
physical-input domain. No extrapolated size or unconditional speedup is used.
"""
from pathlib import Path
import json
import re
import build_word_statistics as build
from validate_cycle_stock_experiment import audit, read, sha
from validate_registry_scope import source_checks
from validate_standard_gamma import derived_port
from validate_scalar_degree import source_input
from validate_implementation_boundary import roots
from measure_statistics_dependencies import closure

ROOT = Path(__file__).resolve().parent
DIRECTORY = ROOT/'word_principal'
MAIN = ['GammaWordCompilerPackages','WordSomeElectionModels','WordSomeElectionPackages',
    'WordStatisticsModels','WordStatisticsPackages','InspectWordPrincipal','InspectWordGammaSupport']
FOUNDATIONS = ['GammaWordRecurrenceModels','GammaWordRecurrencePackages','GammaWordDirect',
    'GammaWordDeterminantModels','GammaWordDeterminantPackages','WordPrincipalRoot']


def validate():
    outputs,renames = build.render()
    generation = read(ROOT/'WORD_STATISTICS_REWRITE.json')
    for name,text in outputs.items():
        path = ROOT/(name+'.lean')
        assert path.read_bytes()==text.encode('utf-8')
        assert generation['outputs'][path.name]==dict(sha256=sha(path),lines=len(text.splitlines()))
    for filename,digest in generation['inputs'].items():
        assert sha(ROOT/filename)==digest
    source_checks(read(DIRECTORY/'COMPILATION.json'), MAIN, {name:ROOT/(name+'.lean') for name in MAIN})
    paths = {name:ROOT/(name+'.lean') for name in FOUNDATIONS}
    source_checks(read(DIRECTORY/'FOUNDATION_COMPILATION.json'),FOUNDATIONS,paths)
    before,after=roots('InspectMathematicalPrincipal'),roots('InspectWordPrincipal')
    assert len(before)==len(after)==41
    expected=[('ReducibleFlow.Statement.'+renames[name.removeprefix('ReducibleFlow.Statement.')])
        if name.removeprefix('ReducibleFlow.Statement.') in renames else name for name in before]
    assert after==expected
    audit(read(DIRECTORY/'STATEMENT_DEPENDENCIES.json'),after)
    supporting=roots('InspectWordGammaSupport')
    assert len(supporting)==15 and 'ReducibleFlow.Statement.gamma_compiler_equation' in supporting
    audit(read(DIRECTORY/'SUPPORT_DEPENDENCIES.json'),supporting)
    rows={row['name']:row for row in read(DIRECTORY/'STATEMENT_DEPENDENCIES.json')['declarations']}
    program=closure(['ReducibleFlow.Statement.gammaWordCompiler'],rows)
    forbidden={'ReducibleFlow.Statement.'+name for name in
        ('gammaNumericCensus','gammaPhysicalCensus','gammaTreeSum','gammaCompiler')}
    assert not program & forbidden
    assert not any('cyclicAtlas' in name for name in program)
    assert 'ReducibleFlow.Statement.standardGammaDeterminant' in program
    derived_port(DIRECTORY,['registry_scope_evidence/PORT_PREREQUISITES.json',
        'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json'])
    report=read(DIRECTORY/'BUILD_REPORT.json')
    source=DIRECTORY/'WordPrincipalChallenge.lean'
    assert report['sha256']==sha(source)
    assert report['lines']==len(source.read_bytes().splitlines())<=10000
    assert report['bytes']==source.stat().st_size
    for filename,digest in report['inputs'].items():
        assert sha(source_input(filename))==digest,filename
    assert report['unconstrained_computational_definition_holes']==0  # generation claim only
    assert report['whole_paper_complete'] is False
    config=read(DIRECTORY/'comparator.json')
    assert config['definition_names']==[]
    assert set(config['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'}
    assert set(config['theorem_names'])==set(report['named_proposition_targets']) | set(report['proposition_only_compiler_auxiliaries'])
    current=dict(lines=report['lines'],bytes=report['bytes'],sha256=report['sha256'],
        theorem_targets=report['theorem_targets'],
        within_Challenge_caps=report['lines']<=1000 and report['bytes']<=102400,
        standalone_compilation_pass=False,actual_computational_hole_audit_pass=False)
    control=read(ROOT/'mathematical_principal/BUILD_REPORT.json')
    assert current['lines']>control['lines'] and current['bytes']>control['bytes']
    text=(DIRECTORY/'WordPrincipalChallenge.lean').read_text(encoding='utf-8')
    assert 'structure WordStatisticsSpecification : Prop where' in text
    assert 'theorem gamma_word_compiler_equation ' in text
    assert 'theorem gamma_compiler_equation ' not in text
    assert generation['invalid_input_algorithm_agreement_claimed'] is False
    assert generation['original_implementation_unfold_law_retained_in_support'] is True
    assert all(line.split()[-1].startswith(('Mathlib.','Init.')) for line in text.splitlines()
        if line.startswith('public import '))
    for name in [*MAIN,*FOUNDATIONS]:
        text=(ROOT/(name+'.lean')).read_text(encoding='utf-8')
        assert text.startswith('module\n') and len(text.splitlines())<=10000
        assert not re.search(r'\b(?:sorry|admit)\b',text)
    return dict(all_24_subjects_and_five_some_producer_clauses_preserved=True,
        complete_contract_transport_proved=True,original_unfold_law_preserved_in_support=True,
        program_has_no_physical_action_tree_scan_or_census_operand=True,
        program_uses_standard_determinant=True,full_original_valid_input_domain_preserved=True,
        invalid_input_algorithm_agreement_claimed=False,all_41_principal_positions_accounted_for=True,
        profile=current,previous_lines=control['lines'],previous_bytes=control['bytes'],
        line_reduction=control['lines']-current['lines'],byte_reduction=control['bytes']-current['bytes'],
        actually_smaller=current['lines']<control['lines'] and current['bytes']<control['bytes'],
        rejected_as_publication_replacement=True,
        independent_candidate_verification_not_run_because_larger=True,
        official_Comparator_Lean_NanoDa_pass=False,release_root_migrated=False,
        whole_paper_complete=False,clean_release_build=False)


if __name__=='__main__':
    result=validate()
    (DIRECTORY/'VALIDATION.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result,indent=2))
