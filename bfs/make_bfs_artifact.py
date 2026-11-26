"""Package the supplement without rewriting sources; ignored files cannot be commit-certified."""
from pathlib import Path
from datetime import datetime, timezone
import argparse, hashlib, json, platform, subprocess, sys, zipfile

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ['LICENSE', 'graph.py', 'bfs.py', 'lnf/formal/tools/memory_exec.py'] + ['bfs/' + p for p in (
    'bfs_tree.py', 'test_bfs_tree.py', 'lex_cert.py', 'bfs_inc.py',
    'bfs_dec.py', 'bfs_lex.py', 'bench_paper.py', 'run_bench.py',
    'verify_paper_data.py', 'SPEC.md', 'HISTORY.md', 'README_ARTIFACT.md',
    'paper_data5.json', 'bench_checkpoint.json', 'round10.log', 'round11.log',
    'make_bfs_artifact.py', 'analyze_workloads.py', 'workload_analysis.json',
    'test_exhaustive_updates.py', 'run_exhaustive_updates.py',
    'test_boundary_model.py', 'formal/Boundary.lean', 'formal/lean-toolchain',
    'formal/README.md', 'formal/check.py', 'formal/resource_limits.py', 'verification/lean_check.json',
    'test_lean_reference.py', 'formal/ReferenceMain.lean', 'verification/lean_reference.json',
    'test_lean_stored.py', 'formal/StoredMain.lean', 'verification/lean_stored.json',
    'test_lean_candidate.py', 'formal/CandidateMain.lean', 'verification/lean_candidate.json',
    'verification/boundary_model.json', 'verification/exhaustive/SUMMARY.json',
    'check_fringe_scale.py', 'plot_fringe_scale.py', 'analyze_fringe_scale.py',
    'formal/COVERAGE_STATEMENT.txt', 'formal/PRIMITIVE_MODEL.md',
    'formal/NEXT_PROOF_OBLIGATIONS.md', 'formal/FULL_VERIFICATION_GOAL.md', 'check_fringe_adversarial.py'
    )] + ['bfs/formal/' + m + '.lean' for m in (
        'Order', 'MemberLists', 'History', 'Dynamic', 'Size', 'Partition',
        'Reachability', 'Inert', 'Examples', 'Execution', 'Completion', 'Relabel',
        'Metric', 'Instability', 'Writes', 'EventCharge', 'MemoWalk', 'ParentState',
        'VerifiedUpdate', 'CertificateIndex', 'Fringe', 'FringeGrouping',
        'FringeInput', 'HistoryLinear', 'FringeExact', 'FringeProgram',
        'CellCompletion', 'CellBoundary', 'CellUpdate', 'CertificateIntervals', 'ActualDistances',
        'IndexedLinks', 'IndexedSplit', 'IndexedOwners', 'NeighborGroups', 'IndexedCells',
        'IndexedRefinement', 'NeighborSweep', 'NeighborOrder', 'IndexedSeed', 'IndexedFront',
        'CellwiseReplay', 'IndexedReach', 'IndexedMachine', 'IndexedCompletion', 'IndexedCost',
        'IndexedResume', 'PrefixVisited', 'IndexedUpdate', 'CertificateHeap', 'CertificateContext',
        'CertificateRecord', 'CertificatePop', 'CertificateHit', 'CertificateFootprint',
        'StoredCertificateWalk', 'StoredCertificateFringe', 'CertificateCellMap', 'CertificateMachine',
        'CertificatePending', 'CertificateSweep', 'CertificateMachinePop', 'CertificateAdvance',
        'StoredMachine', 'StoredCompletion', 'StoredCost', 'StoredFinish',
        'CertificateIdentity', 'CertificateLeafMap', 'LeafMaintenance', 'LeafMachine',
        'LeafCompletion', 'LeafInput', 'StoredCut', 'StoredFringeInput', 'StoredFringeProgram',
        'CertificateReclaim', 'StoredCutForest', 'CertificateCollapse',
        'CollapseStore', 'CollapseMaps', 'RecordedSupport', 'CollapseView', 'CutContext',
        'CutLoop', 'CutRebuild', 'CutSeeding', 'CutPartition', 'StoredCutRestore',
        'IndexedDrain', 'IndexedDrainBound', 'NamedSeed', 'NamedSeedContents', 'CutCollect',
        'CutReuse', 'StoredCutReuse', 'BoundaryFork', 'BoundaryLists', 'BoundaryLocal',
        'BoundaryContext', 'BoundaryClassified', 'BoundaryFragment', 'BoundaryRows',
        'BoundaryParent', 'BoundaryLocate', 'BoundaryProgram', 'BoundaryRowContext',
        'BoundarySlots', 'BoundarySplice', 'BoundaryRowsCorrect', 'BoundaryAssemble',
        'BoundarySeed', 'CutPending', 'StoredBoundary', 'LeafFinish', 'StoredPrefix',
        'StoredUpdate', 'StoredUpdateBound', 'InitialView', 'InitialState',
        'InitialSearch', 'StoredExecutable', 'PositionStore', 'LinkedRead', 'LinkedCut',
        'OrderLinks', 'GlobalOrder', 'PartitionIdentity', 'PartitionRead', 'StoredEnumeration',
        'LeafModel', 'OrderCore', 'OrderUpdate', 'RankStore', 'RankIndex', 'RankCore', 'RankUpdate', 'PrefixLevels', 'RankPrefix', 'PositionMinimum', 'FirstMinimum', 'IndexedParent', 'AuxFields', 'AuxStep', 'AuxRun', 'AuxMass', 'AuxCore', 'AuxUpdate', 'ChildrenLists', 'ChildrenEdit', 'ChildrenRun', 'ChildrenInit', 'ChildrenBridge', 'ChildrenCore', 'ChildrenUpdate', 'LevelValues', 'LevelEnds', 'LevelStore', 'LevelRun', 'LevelCore', 'LevelUpdate', 'LevelShape', 'LevelEndpointSpec', 'BoundaryTrace', 'BoundaryArray', 'BoundaryTrim', 'BoundaryPrefix', 'BoundaryAdvance', 'BoundaryResume', 'RawLevelCore', 'RawLevelUpdate', 'SelectiveParentView', 'ParentPrefixEdit', 'DeletionPrefixScan', 'HeadFields', 'HeadInsert', 'HeadDelete', 'ParentDistanceFacts', 'SettledLevels', 'FirstHitStore', 'FirstHitView', 'FirstHitReady', 'FirstHitGraph', 'FirstHitFold', 'FirstHitRow', 'FirstHitResume', 'FirstHitFrame', 'FirstHitCleanup', 'FirstHitCut', 'HeadProgram', 'SelectiveFields', 'SelectiveUpdate', 'SelectiveChildrenUpdate', 'SelectiveRawUpdate', 'OwnedChildLists', 'OwnedChildRelease', 'OwnedChildMove', 'OwnedChildOwners', 'OwnedChildFamily', 'VirtualTree', 'VirtualParentWrites', 'VirtualTreeFacts', 'VirtualEdges', 'VirtualNodes', 'VirtualLevels', 'VirtualPrepare', 'VirtualReparent', 'VirtualFirstHit', 'VirtualFirstHitRow', 'VirtualFirstHitResume', 'VirtualCompleted', 'VirtualHeadTests', 'VirtualHeadInsert', 'VirtualHeadDelete', 'VirtualHeadProgram', 'VirtualNodeRemoval', 'VirtualProjection', 'VirtualCleanupStep', 'VirtualCleanupInvariant', 'VirtualCleanupRun', 'VirtualOldRanks', 'SelectiveDeadFields', 'VirtualBeforeCleanup', 'VirtualCleanupInput', 'VirtualSelectiveFields', 'VirtualCore', 'VirtualUpdate', 'VirtualDiscovery', 'VirtualDiscoveryReady', 'VirtualDiscoveryRow', 'VirtualDiscoveryGraph', 'VirtualDiscoveryRun', 'VirtualTreeInit', 'VirtualInit', 'VirtualFreshLeaf', 'VirtualLevelCore', 'VirtualRawUpdate', 'CleanupBuckets', 'CleanupBucketIndex', 'CleanupBucketOrder', 'CleanupResidue', 'CleanupBucketInput', 'CleanupPositionFrame', 'CleanupPositionJoin', 'DeferredGlobal', 'DeferredOrder', 'DeferredRank', 'DeferredPrefix', 'VirtualPositionFrame', 'CleanupFilterSafety', 'BucketTail', 'BucketFields', 'BucketUpdate', 'BucketRawUpdate', 'CircularStore', 'CircularProgram', 'CircularEdits', 'CircularAppend', 'CircularRemove', 'CircularFrame', 'CircularFamily', 'CircularTransfer', 'CircularNull', 'CircularIndex', 'CircularIndexAppend', 'CircularIndexErase', 'CircularIndexTransfer', 'CircularIndexValues', 'CircularRelation', 'CircularOwnership', 'CircularIndexInit', 'CircularTree', 'CircularTreeEdges', 'CircularTreeNodes', 'CircularTreeLevels', 'CircularTreePrepare', 'CircularTreeReparent', 'CircularDiscovery', 'CircularDiscoveryRow', 'CircularDiscoveryRun', 'CircularTreeInit', 'CircularCore', 'CircularInit', 'CircularLevelCore', 'CircularFirstHit', 'CircularFirstHitRow', 'CircularFirstHitResume', 'CircularHeadTests', 'CircularHeadInsert', 'CircularHeadDelete', 'CircularHeadProgram', 'CircularCleanupStep', 'CircularCleanupRun', 'CircularBeforeCleanup', 'CircularPositionFrame', 'CircularBucketTail', 'CircularBucketFields', 'CircularBucketUpdate', 'CircularRawUpdate', 'TranspositionValidity', 'ClassicalLabels', 'RootedLabels', 'ComponentCut', 'ComponentOrders', 'EqualLabels', 'SelectionSlices', 'RecordedSubtree', 'PopSlice', 'SliceProjection', 'LabelClasses', 'PopValidity', 'SelectedStamps', 'SliceMarks', 'NoPopEvent', 'SliceMarkCorrect', 'SliceMarkRoot', 'SliceMarkProgram', 'SliceMarkBound', 'SpanAnnotation', 'SpanLocations', 'GenericForest', 'SpanForest', 'ForestSound', 'ForestFamily', 'RootForm', 'ForestRange', 'RootProgram', 'ForestIntervals', 'ForestStructure', 'ForestMapping', 'ForestMeaning', 'ProjectionProgram', 'ProjectionCorrect', 'ProjectionCost', 'LeafConvention', 'SeparationGraphs', 'StarGraph', 'StarCount', 'StarEnumeration', 'StarTree', 'StarWalk', 'StarWalkCost', 'IndexedPrepend', 'IndexedRead', 'RootIdentity', 'TreeBagCompare', 'TreeGather', 'FringeOutput', 'IndexedFocus', 'TreeCompare', 'CertificateFocus', 'StoredExtract', 'TreeWeight', 'StoredFocus', 'StoredSize', 'NamedReplay', 'GraphMeasure', 'NamedInitial', 'RootHeader', 'StoredReadModel', 'NamedVerifier', 'VerifierOrder', 'VerifierProjection', 'VerifierSuite', 'CandidateTree', 'RawMapCheck', 'CandidateForget', 'CandidatePopulate', 'CandidateCollect', 'CandidateRest', 'CandidateIds', 'CandidateCaches', 'CandidateCertificate', 'CandidateBounds', 'All'
    )]

def git(*args, optional=False):
    p = subprocess.run(['git', *args], cwd=ROOT, capture_output=True)
    if p.returncode and not optional:
        raise RuntimeError(p.stderr.decode(errors='replace'))
    return p.stdout if p.returncode == 0 else None

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--allow-dirty', action='store_true')
    parser.add_argument('--output', default='artifacts/dynlexbfs_artifact.zip')
    args = parser.parse_args()
    head = git('rev-parse', 'HEAD').decode().strip()
    status = git('status', '--porcelain').decode()
    raw = sorted(p.relative_to(ROOT).as_posix() for p in (ROOT/'bfs/raw').glob('*.json.gz'))
    paper = json.loads((ROOT/'bfs/paper_data5.json').read_text())
    expected_raw = {
        f'bfs/raw/{key}-s{seed:02d}-{mode}.json.gz'
        for key in paper['families'] for seed in paper['meta']['seeds']
        for mode in ('dyn','reb','order')
    } | {
        f'bfs/raw/{key}-s{seed:02d}-{mode}.json.gz'
        for key in paper['families'] for seed in paper['meta']['seeds'][:3]
        for mode in ('dynmem','rebmem')
    } | {'bfs/raw/adversarial.json.gz'} | {
        f"bfs/raw/path-n{paper['adversarial']['n']}-s{seed:02d}-adv.json.gz"
        for seed in paper['adversarial'].get('repeats', [])
    }
    if set(raw) != expected_raw:
        raise RuntimeError('Paper raw-file inventory mismatch: missing=' +
            repr(sorted(expected_raw-set(raw))) + '; unexpected=' +
            repr(sorted(set(raw)-expected_raw)))
    summary = json.loads((ROOT/'bfs/verification/exhaustive/SUMMARY.json').read_text())
    if summary['status'] != 'complete':
        raise RuntimeError('Exhaustive campaign is incomplete.')
    shards = ['bfs/verification/exhaustive/' + n for n in summary['shards']]
    scale = json.loads((ROOT/'bfs/verification/fringe_scale/SUMMARY.json').read_text())
    if scale['status'] != 'complete' or scale['operations'] != 48040 or scale['fringe_calls'] != 21704:
        raise RuntimeError('Untimed fringe scale campaign is incomplete.')
    scale_files = ['bfs/verification/fringe_scale/' + n for n in
        ['SUMMARY.json', 'COUNTS.csv', 'fringe_scale.png', 'fringe_scale.svg',
         'RATIOS.json', 'RATIOS.csv', 'RATIOS.md'] +
        [c['config']+'.json.gz' for c in scale['configs']]]
    adversarial_files = ['bfs/verification/fringe_adversarial/' + n for n in
        ['SUMMARY.json', 'COUNTS.json.gz', 'LABELINGS.json', 'RATIOS.csv', 'RATIOS.md']]
    payload = {p: (ROOT / p).read_bytes() for p in MANIFEST + raw + shards + scale_files + adversarial_files}
    adversarial = json.loads(payload['bfs/verification/fringe_adversarial/SUMMARY.json'])
    if (adversarial['status'] != 'complete' or adversarial['n'] != 2000
            or adversarial['new_relabelled_calls'] != 400 or adversarial['identity_calls'] != 40
            or adversarial['total_calls'] != 440
            or not all(adversarial[k] for k in ('all_states_validated',
                'identity_reproduces_all_baseline_counters', 'all_visit_bounds_passed',
                'all_primitive_bounds_passed'))):
        raise RuntimeError('Relabelled adversarial counter campaign is incomplete.')
    for group in ('source_sha256', 'baseline_sha256', 'data_sha256'):
        for name, sha in adversarial[group].items():
            p = 'bfs/verification/fringe_adversarial/'+name if group == 'data_sha256' else name
            if hashlib.sha256(payload[p]).hexdigest() != sha:
                raise RuntimeError('Relabelled adversarial input mismatch: ' + p)
    for name, sha in scale['source_sha256'].items():
        if hashlib.sha256(payload[name]).hexdigest() != sha:
            raise RuntimeError('Fringe scale tested source mismatch: ' + name)
    ratios = json.loads(payload['bfs/verification/fringe_scale/RATIOS.json'])
    if ratios['status'] != 'complete' or ratios['configurations'][0]['calls'] != 21704:
        raise RuntimeError('Fringe ratio analysis is incomplete.')
    for name, sha in ratios['source_sha256'].items():
        p = 'bfs/analyze_fringe_scale.py' if name == 'analyze_fringe_scale.py' else 'bfs/verification/fringe_scale/'+name
        if hashlib.sha256(payload[p]).hexdigest() != sha:
            raise RuntimeError('Fringe ratio input source mismatch: ' + p)
    statement = payload['bfs/formal/COVERAGE_STATEMENT.txt'].decode('utf-8').replace('\r\n', '\n').strip()
    for p in ['bfs/formal/README.md', 'bfs/README_ARTIFACT.md', 'bfs/SPEC.md']:
        if payload[p].decode('utf-8').replace('\r\n', '\n').count(statement) != 1:
            raise RuntimeError('Canonical coverage statement missing or changed: ' + p)
    for name, sha in summary['shards'].items():
        if hashlib.sha256(payload['bfs/verification/exhaustive/'+name]).hexdigest() != sha:
            raise RuntimeError('Exhaustive shard checksum mismatch: ' + name)
    for name, sha in summary['source_sha256'].items():
        if hashlib.sha256(payload[name]).hexdigest() != sha:
            raise RuntimeError('Exhaustive tested source mismatch: ' + name)
    boundary = json.loads(payload['bfs/verification/boundary_model.json'])
    for name, sha in boundary['source_sha256'].items():
        if hashlib.sha256(payload[name]).hexdigest() != sha:
            raise RuntimeError('Boundary tested source mismatch: ' + name)
    formal = json.loads(payload['bfs/verification/lean_check.json'])
    if formal['toolchain'] != 'leanprover/lean4:v4.33.1' or formal['kernel_replay']['status'] != 'passed':
        raise RuntimeError('The pinned fresh-kernel proof check is not complete.')
    for name, sha in formal['sources_sha256'].items():
        if hashlib.sha256(payload[name]).hexdigest() != sha:
            raise RuntimeError('Lean checked source mismatch: ' + name)
    candidate = json.loads(payload['bfs/verification/lean_candidate.json'])
    if (candidate['status'] != 'complete' or not candidate['fresh_source_build']
            or candidate['lean_pin'] != 'leanprover/lean4:v4.33.1'
            or candidate['graphs'] != 4237 or candidate['requests'] != 58536):
        raise RuntimeError('Direct supplied-certificate comparisons are incomplete.')
    for name, sha in candidate['source_sha256'].items():
        if hashlib.sha256(payload[name]).hexdigest() != sha:
            raise RuntimeError('Candidate-comparison source mismatch: ' + name)
    reference = json.loads(payload['bfs/verification/lean_reference.json'])
    if reference['status'] != 'complete' or reference['counts']['updates'] != 94184:
        raise RuntimeError('Lean/Python comparison is incomplete.')
    if reference['counts'].get('cell_composition_updates') != 45156:
        raise RuntimeError('Composed functional update comparisons are incomplete.')
    for name, sha in reference['source_sha256'].items():
        if hashlib.sha256(payload[name]).hexdigest() != sha:
            raise RuntimeError('Lean/Python tested source mismatch: ' + name)
    stored = json.loads(payload['bfs/verification/lean_stored.json'])
    if (stored['status'] != 'complete' or not stored['fresh_source_build']
            or stored['toolchain'] != 'leanprover/lean4:v4.33.1'
            or stored['counts']['static_searches'] < 4165
            or stored['configurations'].get('exhaustive-n4', {}).get('graphs') != 4096):
        raise RuntimeError('Fresh stored-program comparison is incomplete.')
    for name, sha in stored['source_sha256'].items():
        if hashlib.sha256(payload[name]).hexdigest() != sha:
            raise RuntimeError('Stored-program tested source mismatch: ' + name)
    workload = json.loads(payload['bfs/workload_analysis.json'])
    for name, sha in workload['raw_sha256'].items():
        if hashlib.sha256(payload['bfs/raw/' + name]).hexdigest() != sha:
            raise RuntimeError('Derived workload raw data mismatch: ' + name)
    data = json.loads(payload['bfs/paper_data5.json'])
    for p, expected in data['meta']['source_sha256'].items():
        if hashlib.sha256(payload[p]).hexdigest() != expected:
            raise RuntimeError('Benchmark source hash mismatch: ' + p)
    if 'finished_utc' not in json.loads(payload['bfs/bench_checkpoint.json']):
        raise RuntimeError('Benchmark campaign is incomplete.')
    differences = []
    for p, content in payload.items():
        committed = git('show', f'HEAD:{p}', optional=True)
        if committed != content:
            differences.append(dict(path=p, reason='absent from commit' if committed is None
                                    else 'working content differs from commit'))
    certified = not status and not differences
    if not certified and not args.allow_dirty:
        raise SystemExit('Payload is not certified against HEAD. Use --allow-dirty for a '
                         'labelled local development archive, or finish the release first.')
    version = dict(commit=head,
        tag=(git('describe', '--tags', '--exact-match', optional=True) or b'(no tag)').decode().strip(),
        status='MATCHES CLEAN LOCAL COMMIT' if certified else 'DEVELOPMENT BUILD; NOT COMMIT-CERTIFIED',
        public_release_verified=False, built_utc=datetime.now(timezone.utc).isoformat(),
        python=sys.version.split()[0], platform=platform.platform(),
        git_status=status, payload_differences=differences,
        provenance='Individual SHA-256 hashes identify this payload. A local commit alone '
                   'does not certify ignored/untracked data or public availability.')
    payload['VERSION.txt'] = (json.dumps(version, indent=2) + '\n').encode()
    payload['SHA256SUMS'] = ''.join(f'{hashlib.sha256(content).hexdigest()}  {p}\n'
                                  for p, content in sorted(payload.items())).encode('ascii')
    out = (ROOT / args.output).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    temporary = out.with_suffix(out.suffix + '.tmp')
    with zipfile.ZipFile(temporary, 'w', zipfile.ZIP_DEFLATED) as z:
        for p, content in sorted(payload.items()):
            z.writestr(p, content)
    temporary.replace(out)
    print(f'Wrote {out}: {len(payload)} members; {out.stat().st_size / 1e6:.2f} MB')
    print(version['status'])
    print('Archive SHA-256:', hashlib.sha256(out.read_bytes()).hexdigest())

if __name__ == '__main__':
    main()
