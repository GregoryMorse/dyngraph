"""Partition exactly nine user-authorized implementation laws, mechanically.

Original declarations and proofs remain untouched. All field types are copied
literally; the generated equivalences reconstruct every original field from
the principal/support pair, rather than asserting that both sides are true.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PARTITIONS = {
    'layerSieve':('FactoredLayerModels','FactoredLayerSpecification','MathematicalLayerSpecification',
        'LayerImplementationLaws',['sourceRows'],'u,v,w'),
    'plainTransfer':('PopulationPlainModels','PopulationTowerPlainSpecification','MathematicalPlainSpecification',
        'PlainImplementationLaws',['recurrence','fuel','smaller'],'u'),
    'refinedTransfer':('DenseHistogramSpecificationModels','DenseHistogramSpecification','MathematicalRefinedSpecification',
        'RefinedImplementationLaws',['recurrence','fuel','smaller'],'u'),
    'recursiveLevels':('PopulationRecursiveModels','PopulationTowerRecursiveSpecification','MathematicalRecursiveSpecification',
        'RecursiveImplementationLaws',['fuel'],'u'),
    'closedTowers':('PopulationClosedTowerModels','PopulationClosedTowerSpecification','MathematicalClosedTowerSpecification',
        'ClosedTowerImplementationLaws',['fuel'],''),
}
HELPER_UNIVERSES = dict(layerSieve='u,v',plainTransfer='u',refinedTransfer='u',recursiveLevels='',closedTowers='')
ITERATION_FIELDS = {
    'plainTransfer':'''  initial : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) key,
    populationTowerScalarFuel cones focus 0 cache key=scalarTerminalValue cones cache key
  successor : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    fuel (cache : LayerPlainProductionCacheData C) key,
    populationTowerScalarFuel cones focus (fuel+1) cache key=scalarTerminalValue cones cache key+
      populationTowerScalarStep cones focus cache (populationTowerScalarFuel cones focus fuel) key
''',
    'refinedTransfer':'''  initial : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    width (cache : DenseRefinedCache C) key histogram,
    denseRefinedFuel cones focus width 0 cache key histogram=denseTerminalValue cones width cache key histogram
  successor : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    width fuel (cache : DenseRefinedCache C) key histogram,
    denseRefinedFuel cones focus width (fuel+1) cache key histogram=denseTerminalValue cones width cache key histogram+
      denseRefinedStep cones focus width cache (denseRefinedFuel cones focus width fuel) key histogram
''',
}
HEADER = ('module\npublic import StandardStatisticsModels\n\n@[expose] public section\n'
    'noncomputable section\nnamespace ReducibleFlow.Statement\n'
    'open ReducibleFlow.Formal\nopen Classical\nuniverse u v w\n\n')
FOOTER = 'end ReducibleFlow.Statement\n'


def fields(module,name):
    text = (ROOT/(module+'.lean')).read_text(encoding='utf-8')
    body = text.split('structure '+name+' : Prop where',1)[1]
    next_command = re.search(r'^\S',body,re.M)
    if next_command:
        body = body[:next_command.start()]
    starts = list(re.finditer(r'^  (\w+) :',body,re.M))
    assert starts
    result = {}
    for index,match in enumerate(starts):
        end = starts[index+1].start() if index+1<len(starts) else len(body)
        result[match[1]] = body[match.start():end].rstrip()+'\n'
    return result


def typed(name,universes):
    return name+('.{'+universes+'}' if universes else '')


def render():
    principal,support,proofs = [HEADER],[HEADER],[HEADER.replace(
        'public import StandardStatisticsModels','public import ImplementationBoundaryModels\n'
        'public import ImplementationBoundarySupportModels\npublic import StandardStatisticsPackages')]
    details = {}
    for field,(module,old,new,helper,moved,universes) in PARTITIONS.items():
        original = fields(module,old)
        assert set(moved)<=original.keys()
        kept = [name for name in original if name not in moved]
        assert 'recurrence' in kept or field=='layerSieve' or field in ITERATION_FIELDS
        principal.append('/-- Original mathematical laws, with only the explicitly audited implementation laws separated. -/\n'
            +'structure '+new+' : Prop where\n'+ITERATION_FIELDS.get(field,'')+''.join(original[name] for name in kept)+'\n')
        support.append('/-- Exact separated implementation fields; not assumptions of the public theorem. -/\n'
            +'structure '+helper+' : Prop where\n'+''.join(original[name] for name in original if name in moved)+'\n')
        pair = typed(new,universes)+' ∧ '+typed(helper,HELPER_UNIVERSES[field])
        proofs.append('theorem implementation_boundary_'+field+' : '+typed(old,universes)+' ↔\n    '+pair+' := by\n'
            +'  constructor\n  · intro h\n    exact ⟨⟨'+', '.join((['by intros; rfl','by intros; rfl'] if field in ITERATION_FIELDS else [])+['h.'+name for name in kept])+'⟩, ⟨'
            +', '.join('h.'+name for name in original if name in moved)+'⟩⟩\n'
            +'  · rintro ⟨principal, support⟩\n    exact ⟨'
            +', '.join(('support.' if name in moved else 'principal.')+name for name in original)+'⟩\n\n')
        details[field] = dict(source_module=module,original_contract=old,principal_contract=new,
            supporting_contract=helper,original_fields=list(original),principal_fields=kept,supporting_fields=moved,
            explicit_iteration_equations_added=['initial','successor'] if field in ITERATION_FIELDS else [])
    original = fields('StandardStatisticsModels','StandardStatisticsSpecification')
    assert len(original)==24
    principal.append('/-- All 24 principal subjects; all graph/count/recurrence and algorithm claims remain. -/\n'
        +'structure MathematicalStatisticsSpecification : Prop where\n')
    support.append('/-- The nine separated laws, preserving the complete original proof interface. -/\n'
        +'structure StatisticsImplementationLaws : Prop where\n')
    for field,body in original.items():
        if field in PARTITIONS:
            _,old,new,helper,_,universes = PARTITIONS[field]
            assert body.count(old)==1
            principal.append(body.replace(old,new))
            support.append('  '+field+' : '+typed(helper,HELPER_UNIVERSES[field])+'\n')
        else:
            principal.append(body)
    principal.append('\n')
    support.append('\n')
    proofs.append('theorem implementation_boundary_full : StandardStatisticsSpecification.{u,v,w} ↔\n'
        +'    MathematicalStatisticsSpecification.{u,v,w} ∧ StatisticsImplementationLaws.{u,v} := by\n'
        +'  constructor\n  · intro h\n    constructor\n    · exact {\n')
    for field in original:
        value = '(implementation_boundary_'+field+'.mp h.'+field+').1' if field in PARTITIONS else 'h.'+field
        proofs.append('        '+field+' := '+value+'\n')
    proofs.append('      }\n    · exact {\n')
    for field in PARTITIONS:
        proofs.append('        '+field+' := (implementation_boundary_'+field+'.mp h.'+field+').2\n')
    proofs.append('      }\n  · rintro ⟨principal, support⟩\n    exact {\n')
    for field in original:
        value = 'implementation_boundary_'+field+'.mpr ⟨principal.'+field+', support.'+field+'⟩' if field in PARTITIONS else 'principal.'+field
        proofs.append('      '+field+' := '+value+'\n')
    proofs.append('    }\n\n'
        +'theorem mathematical_statistics_package : MathematicalStatisticsSpecification.{u,v,w} :=\n'
        +'  (implementation_boundary_full.mp standard_statistics_package).1\n\n'
        +'theorem statistics_implementation_laws : StatisticsImplementationLaws.{u,v} :=\n'
        +'  (implementation_boundary_full.{u,v,0}.mp standard_statistics_package.{u,v,0}).2\n\n')
    outputs = dict(ImplementationBoundaryModels=''.join(principal)+FOOTER,
        ImplementationBoundarySupportModels=''.join(support)+FOOTER,
        ImplementationBoundaryPackages=''.join(proofs)+FOOTER)
    return outputs,details


if __name__=='__main__':
    outputs,details = render()
    inputs = [ROOT/(row[0]+'.lean') for row in PARTITIONS.values()]+[ROOT/'StandardStatisticsModels.lean',Path(__file__)]
    report = dict(authorization='2026-11-05: user explicitly approved separating internal cache/fuel/row-encoding laws; preserve all principal results and proofs.',
        partitions=details,separated_laws=sum(len(row['supporting_fields']) for row in details.values()),
        all_24_principal_subjects_preserved=True,original_sources_modified=False,
        reconstruction='Each original field is projected/reassembled from the exact principal/support conjunction.',
        inputs={path.name:hashlib.sha256(path.read_bytes()).hexdigest() for path in inputs},outputs={},
        native_compilation_pass=False,independent_comparison_pass=False,whole_paper_complete=False)
    for name,text in outputs.items():
        assert len(text.splitlines())<=10000 and not re.search(r'\b(?:sorry|admit)\b',text)
        (ROOT/(name+'.lean')).write_bytes(text.encode('utf-8'))
        report['outputs'][name+'.lean'] = dict(sha256=hashlib.sha256(text.encode()).hexdigest(),lines=len(text.splitlines()))
    (ROOT/'IMPLEMENTATION_BOUNDARY_BUILD.json').write_bytes((json.dumps(report,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(report,indent=2))
