"""Measure literal declaration footprints, without changing any statement.

These are dependency diagnostics, not regenerated Challenge sizes, lower
bounds, scope changes or verification results. Shared declarations count once.
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PREFIX = 'ReducibleFlow.Statement.'
GROUPS = {
    'normalForm':['ReducibleFlow.Formal.'+name for name in
        ('Loopless','Strong','Reach','PartitionStep','discretePartition',
         'PartitionNormal','PartitionOneCell','HasUnpointedHeader')],
    'someComponents':['ReducibleFlow.Formal.'+name for name in
        ('SomeElectionReducible','NonSourceElectionRegions','SourceComponent','componentRelation','T1T2Collapse')],
    'everyComponents':['ReducibleFlow.Formal.'+name for name in
        ('EveryElectionReducible','NonSourceElectionRegions','SourceComponent','componentRelation','T1T2Collapse')],
    'moments':[PREFIX+'MomentSpecification'],
    'labeledElections':[PREFIX+'ElectionSpecification'],
    'massRecurrence':[PREFIX+'MassSpecification'],
    'massEvaluation':[PREFIX+'GroupedMassEvaluationSpecification'],
    'twoProtectedRoots':[PREFIX+'ClosedTwoHeaderSpecification'],
    'gamma':[PREFIX+'GammaPhysicalSpecification'],
    'determinant':[PREFIX+'StandardGammaDeterminantSpecification'],
    'someProducer':[PREFIX+'CompiledSomeElectionSpecification'],
    'everyProducer':[PREFIX+'BareEveryElectionSpecification'],
    'core':[PREFIX+'QuotientCoreCountingSpecification'],
    'levels':[PREFIX+'LevelConjunctionSpecification'],
    'dagTables':[PREFIX+'DagCoverageSpecification',PREFIX+'RefinedDagSpecification'],
    'flatMaster':[PREFIX+'FlatMasterSpecification'],
    'refinedLifts':[PREFIX+'ScalarRefinedLiftSpecification'],
    'focusOrbits':[PREFIX+'FocusOrbitSpecification'],
    'layerSieve':[PREFIX+'FactoredLayerSpecification'],
    'plainTransfer':[PREFIX+'PopulationTowerPlainSpecification'],
    'refinedTransfer':[PREFIX+'DenseHistogramSpecification'],
    'recursiveLevels':[PREFIX+'PopulationTowerRecursiveSpecification'],
    'physicalTowers':[PREFIX+'TowerPopulationSpecification'],
    'closedTowers':[PREFIX+'PopulationClosedTowerSpecification'],
}
CLUSTERS = {
    'inverse_contraction_and_elections':list(GROUPS)[:12],
    'refined_marked_level_workflow':list(GROUPS)[12:],
}
DECLARATION = re.compile(r'^(?:@\[[^\n]*\]\s*)?'
    r'(?:(?:noncomputable|public|private|protected|unsafe|partial)\s+)*'
    r'(?:def|abbrev|structure|inductive|class|theorem|instance)\s+([^\s(:{]+)',re.M)


def closure(roots,rows):
    pending,seen = list(roots),set()
    while pending:
        name = pending.pop()
        if name in seen:continue
        seen.add(name)
        if name not in rows:
            assert not name.startswith('ReducibleFlow.'),('Missing project dependency',name)
            continue
        pending.extend(rows[name]['dependencies'])
    return seen & rows.keys()


def footprint_rows(groups,weights):
    membership = Counter(name for footprint in groups.values() for name in footprint)
    return [dict(group=group,literal_declarations=len(names),
        literal_span_lines=sum(weights[name] for name in names),
        unique_literal_declarations=sum(membership[name]==1 for name in names),
        unique_literal_span_lines=sum(weights[name] for name in names if membership[name]==1))
        for group,names in groups.items()]


def measure(directory):
    directory = Path(directory)
    read = lambda path:json.loads(path.read_text(encoding='utf-8'))
    sha = lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
    source = directory/'StandardStatisticsChallenge.lean'
    build = read(directory/'BUILD_REPORT.json')
    assert sha(source)==build['sha256']
    text = source.read_text(encoding='utf-8')
    assert len(text.splitlines())==build['lines']
    model = ROOT/'StandardStatisticsModels.lean'
    assert build['inputs']['development/grouped_statement/StandardStatisticsModels.lean']==sha(model)
    fields = re.findall(r'^  (\w+) :',model.read_text(encoding='utf-8'),re.M)
    assert fields==list(GROUPS),('Unexpected contract fields',fields)
    report = read(directory/'PORT_DEPENDENCIES.json')
    assert build['inputs'][(directory/'PORT_DEPENDENCIES.json').relative_to(ROOT).as_posix()]==sha(directory/'PORT_DEPENDENCIES.json')
    assert report['roots'][0]==PREFIX+'standard_statistics_package' and len(report['roots'])==36
    rows = {row['name']:row for row in report['declarations']}
    assert len(rows)==len(report['declarations'])
    groups = {name:closure(roots,rows) for name,roots in GROUPS.items()}
    groups['additional_principal_roots'] = closure(report['roots'][1:],rows)
    selected = set(build['declarations'])
    namespace,weights = '',{}
    matches = list(DECLARATION.finditer(text))
    for index,match in enumerate(matches):
        preceding = text[:match.start()]
        namespaces = re.findall(r'^namespace (ReducibleFlow\.(?:Formal|Statement))\s*$',preceding,re.M)
        assert namespaces
        namespace = namespaces[-1]
        name = namespace+'.'+match[1]
        assert name in selected,('Unmapped literal declaration',name)
        end = matches[index+1].start() if index+1<len(matches) else len(text)
        assert name not in weights,name
        weights[name] = len(text[match.start():end].splitlines())
    literal_groups = {name:names & weights.keys() for name,names in groups.items()}
    footprints = footprint_rows(literal_groups,weights)
    clustered = {name:set().union(*(literal_groups[field] for field in fields))
        for name,fields in CLUSTERS.items()}
    clustered['additional_principal_roots'] = literal_groups['additional_principal_roots']
    assigned = set().union(*literal_groups.values())
    residual = set(weights)-assigned
    return dict(source=source.relative_to(ROOT).as_posix(),source_sha256=sha(source),
        physical_lines=build['lines'],bytes=build['bytes'],principal_fields=len(fields),
        additional_principal_roots=len(report['roots'])-1,
        measurement='literal declaration spans under compiled data-dependency closure',
        inputs={path.relative_to(ROOT).as_posix():sha(path) for path in
            (source,directory/'BUILD_REPORT.json',directory/'PORT_DEPENDENCIES.json',model,Path(__file__))},
        groups=sorted(footprints,key=lambda row:row['unique_literal_span_lines'],reverse=True),
        cluster_fields=CLUSTERS,clusters=footprint_rows(clustered,weights),
        union_literal_declarations=len(assigned),union_literal_span_lines=sum(weights[name] for name in assigned),
        unassigned_literal_declarations=sorted(residual),
        unassigned_literal_span_lines=sum(weights[name] for name in residual),
        native_project_dependency_closure_complete=True,
        lexical_source_prerequisites_and_contexts_not_regenerated=True,
        regenerated_Challenge_size=False,lower_bound_on_other_presentations=False,
        statement_or_target_modified=False,principal_scope_reclassified=False,
        verification_result=False,whole_paper_complete=False)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory',type=Path,default=ROOT/'standard_statistics')
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    result = measure(args.directory)
    encoded = (json.dumps(result,indent=2)+'\n').encode('utf-8')
    if args.output:args.output.write_bytes(encoded)
    print(encoded.decode('utf-8'))
