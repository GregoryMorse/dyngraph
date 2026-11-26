"""Exact candidate transport of all 24 fields to the word Gamma producer.

This is a mathematical rewrite experiment, not release promotion. Original
functions/proofs stay untouched. The original all-input implementation unfold
law is audited in support; the new all-input unfold law is public. Algorithm
agreement is proved on the full original GammaWordValid domain, not claimed
on nonphysical invalid payloads.
"""
from pathlib import Path
import hashlib
import json
import build_implementation_boundary as boundary

ROOT = Path(__file__).resolve().parent


def render():
    fields = boundary.fields('ImplementationBoundaryModels','MathematicalStatisticsSpecification')
    assert len(fields) == 24 and fields['someProducer'].strip() == 'someProducer : CompiledSomeElectionSpecification'
    models = ('module\npublic import ImplementationBoundaryModels\npublic import WordSomeElectionModels\n\n'
        '@[expose] public section\nnamespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\nuniverse u v w\n\n'
        '/-- Every original principal subject, with the proved word Gamma producer substituted. -/\n'
        'structure WordStatisticsSpecification : Prop where\n'
        + ''.join(body.replace('CompiledSomeElectionSpecification','WordSomeElectionSpecification')
            if name=='someProducer' else body for name,body in fields.items())
        +'\nend ReducibleFlow.Statement\n')
    proofs = ['module\npublic import WordStatisticsModels\npublic import WordSomeElectionPackages\n'
        'public import ImplementationBoundaryPackages\n\n@[expose] public section\n'
        'namespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\nuniverse u v w\n\n'
        'theorem word_statistics_specification_iff : WordStatisticsSpecification.{u,v,w} ↔\n'
        '    MathematicalStatisticsSpecification.{u,v,w} := by\n  constructor\n']
    for direction in ('mp','mpr'):
        proofs.append('  · intro h\n    exact {\n')
        for name in fields:
            value = 'word_some_election_specification_iff.'+direction+' h.someProducer' if name=='someProducer' else 'h.'+name
            proofs.append('      '+name+' := '+value+'\n')
        proofs.append('    }\n')
    proofs.append('\ntheorem word_statistics_package : WordStatisticsSpecification.{u,v,w} :=\n'
        '  word_statistics_specification_iff.mpr mathematical_statistics_package\n\nend ReducibleFlow.Statement\n')
    principal = (ROOT/'InspectMathematicalPrincipal.lean').read_text(encoding='utf-8')
    principal = principal.replace('import all MathematicalPrincipalRoot',
        'import all MathematicalPrincipalRoot\nimport all WordStatisticsPackages')
    renames = dict(mathematical_statistics_package='word_statistics_package',
        gamma_compiler_equation='gamma_word_compiler_equation')
    for old,new in renames.items():
        assert principal.count('ReducibleFlow.Statement.'+old)==1
        principal = principal.replace('ReducibleFlow.Statement.'+old,'ReducibleFlow.Statement.'+new)
    principal = principal.replace('mathematical_principal_dependencies.json','word_principal_dependencies.json')
    return dict(WordStatisticsModels=models, WordStatisticsPackages=''.join(proofs), InspectWordPrincipal=principal),renames


if __name__=='__main__':
    outputs,renames = render()
    inputs = [ROOT/'ImplementationBoundaryModels.lean',ROOT/'InspectMathematicalPrincipal.lean',
        ROOT/'WordSomeElectionModels.lean',ROOT/'WordSomeElectionPackages.lean',Path(__file__)]
    report = dict(all_24_fields_preserved=True,changed_nested_contract='someProducer',
        principal_root_name_crosswalk=renames,original_implementation_unfold_law_retained_in_support=True,
        exact_algorithm_agreement_domain='GammaWordValid',invalid_input_algorithm_agreement_claimed=False,
        candidate_only=True,release_root_migrated=False,whole_paper_complete=False,
        inputs={path.name:hashlib.sha256(path.read_bytes()).hexdigest() for path in inputs},outputs={})
    for name,text in outputs.items():
        assert text.startswith('module\n') and len(text.splitlines())<=10000
        path = ROOT/(name+'.lean')
        path.write_bytes(text.encode('utf-8'))
        report['outputs'][path.name] = dict(sha256=hashlib.sha256(path.read_bytes()).hexdigest(),lines=len(text.splitlines()))
    (ROOT/'WORD_STATISTICS_REWRITE.json').write_bytes((json.dumps(report,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(report,indent=2))
