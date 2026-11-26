"""Transport the entire tower contract and all 24 statistics fields.

Only the population's coordinates change: an explicit quotient of all valid
physical trees replaces the fuel-indexed chart. A proved graph-preserving
bijection transports every weighted observation and every original clause.
"""
from pathlib import Path
import hashlib
import json
import re
import build_implementation_boundary as boundary

ROOT = Path(__file__).resolve().parent
RENAMES = dict(TowerTrees='CoordinateTowerTrees',towerGraph='coordinateTowerGraph',towerTreeMass='coordinateTowerMass')
HEADER = ('module\npublic import CoordinateTowerModels\n\n@[expose] public section\n'
    'namespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\nuniverse u v w\n\n')


def replace_names(text):
    return re.sub(r'\b(?:'+ '|'.join(RENAMES)+r')\b',lambda match:RENAMES[match[0]],text)


def render():
    original = boundary.fields('TowerPopulationModels','TowerPopulationSpecification')
    assert list(original)==['localGrammar','decode','arbitrary','weighted','count']
    population = HEADER+'/-- Complete original five-clause tower contract in coordinate-independent form. -/\n'
    population += 'structure CoordinateTowerPopulationSpecification : Prop where\n'
    population += ''.join(replace_names(body) for body in original.values())+'\nend ReducibleFlow.Statement\n'
    fields=boundary.fields('ImplementationBoundaryModels','MathematicalStatisticsSpecification')
    assert len(fields)==24 and fields['physicalTowers'].strip()=='physicalTowers : TowerPopulationSpecification.{u}'
    models = HEADER.replace('public import CoordinateTowerModels',
        'public import ImplementationBoundaryModels\npublic import CoordinateTowerPopulationModels')
    models += '/-- All 24 original mathematical subjects; only tower coordinates change. -/\n'
    models += 'structure CoordinateStatisticsSpecification : Prop where\n'
    models += ''.join(body.replace('TowerPopulationSpecification','CoordinateTowerPopulationSpecification')
        if name=='physicalTowers' else body for name,body in fields.items())+'\nend ReducibleFlow.Statement\n'
    proofs = [HEADER.replace('public import CoordinateTowerModels','public import CoordinateStatisticsModels\n'
        'public import CoordinateTowerPopulationPackages\npublic import ImplementationBoundaryPackages'),
        'theorem coordinate_statistics_specification_iff : CoordinateStatisticsSpecification.{u,v,w} ↔\n'
        '    MathematicalStatisticsSpecification.{u,v,w} := by\n  constructor\n']
    for direction in ('mp','mpr'):
        proofs.append('  · intro h\n    exact {\n')
        for name in fields:
            value='coordinate_tower_population_specification_iff.'+direction+' h.physicalTowers' if name=='physicalTowers' else 'h.'+name
            proofs.append('      '+name+' := '+value+'\n')
        proofs.append('    }\n')
    proofs.append('\ntheorem coordinate_statistics_package : CoordinateStatisticsSpecification.{u,v,w} :=\n'
        '  coordinate_statistics_specification_iff.mpr mathematical_statistics_package\n\nend ReducibleFlow.Statement\n')
    inspector=(ROOT/'InspectMathematicalPrincipal.lean').read_text(encoding='utf-8')
    inspector=inspector.replace('import all MathematicalPrincipalRoot','import all CoordinatePrincipalRoot')
    assert inspector.count('ReducibleFlow.Statement.mathematical_statistics_package')==1
    inspector=inspector.replace('ReducibleFlow.Statement.mathematical_statistics_package','ReducibleFlow.Statement.coordinate_statistics_package')
    inspector=inspector.replace('mathematical_principal_dependencies.json','coordinate_principal_dependencies.json')
    return dict(CoordinateTowerPopulationModels=population,CoordinateStatisticsModels=models,
        CoordinateStatisticsPackages=''.join(proofs),InspectCoordinatePrincipal=inspector)


if __name__=='__main__':
    outputs=render()
    inputs=[ROOT/'TowerPopulationModels.lean',ROOT/'ImplementationBoundaryModels.lean',
        ROOT/'InspectMathematicalPrincipal.lean',Path(__file__)]
    report=dict(all_five_tower_clauses_preserved=True,all_24_statistics_subjects_preserved=True,
        original_sources_modified=False,principal_root_name_changes=1,
        numerical_algorithms_or_recurrences_changed=False,release_root_migrated=False,whole_paper_complete=False,
        inputs={path.name:hashlib.sha256(path.read_bytes()).hexdigest() for path in inputs},outputs={})
    for name,text in outputs.items():
        assert text.startswith('module\n') and len(text.splitlines())<=10000
        path=ROOT/(name+'.lean')
        path.write_bytes(text.encode('utf-8'))
        report['outputs'][path.name]=dict(sha256=hashlib.sha256(path.read_bytes()).hexdigest(),lines=len(text.splitlines()))
    (ROOT/'COORDINATE_TOWER_BUILD.json').write_bytes((json.dumps(report,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(report,indent=2))
