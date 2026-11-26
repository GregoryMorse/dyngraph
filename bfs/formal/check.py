"""Build pinned proofs from source, audit all axioms, then replay the kernel.

Uses a fresh temporary build; no shipped oleans are trusted. The bundled
leanchecker --fresh also checks imports. This is not an independent kernel.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
import tempfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from resource_limits import require_memory_budget, lean_command

PIN = 'leanprover/lean4:v4.35.0-rc3'
MODULES = ['Boundary', 'Order', 'MemberLists', 'History', 'Dynamic', 'Size',
    'Partition', 'Reachability', 'Inert', 'Examples', 'Execution', 'Completion',
    'Relabel', 'Metric', 'Instability', 'Writes', 'EventCharge', 'MemoWalk',
    'ParentState', 'VerifiedUpdate', 'CertificateIndex', 'Fringe', 'FringeGrouping',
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
    'LeafModel', 'OrderCore', 'OrderUpdate', 'RankStore', 'RankIndex', 'RankCore', 'RankUpdate', 'PrefixLevels', 'RankPrefix', 'PositionMinimum', 'FirstMinimum', 'IndexedParent', 'AuxFields', 'AuxStep', 'AuxRun', 'AuxMass', 'AuxCore', 'AuxUpdate', 'ChildrenLists', 'ChildrenEdit', 'ChildrenRun', 'ChildrenInit', 'ChildrenBridge', 'ChildrenCore', 'ChildrenUpdate', 'LevelValues', 'LevelEnds', 'LevelStore', 'LevelRun', 'LevelCore', 'LevelUpdate', 'LevelShape', 'LevelEndpointSpec', 'BoundaryTrace', 'BoundaryArray', 'BoundaryTrim', 'BoundaryPrefix', 'BoundaryAdvance', 'BoundaryResume', 'RawLevelCore', 'RawLevelUpdate', 'SelectiveParentView', 'ParentPrefixEdit', 'DeletionPrefixScan', 'HeadFields', 'HeadInsert', 'HeadDelete', 'ParentDistanceFacts', 'SettledLevels', 'FirstHitStore', 'FirstHitView', 'FirstHitReady', 'FirstHitGraph', 'FirstHitFold', 'FirstHitRow', 'FirstHitResume', 'FirstHitFrame', 'FirstHitCleanup', 'FirstHitCut', 'HeadProgram', 'SelectiveFields', 'SelectiveUpdate', 'SelectiveChildrenUpdate', 'SelectiveRawUpdate', 'OwnedChildLists', 'OwnedChildRelease', 'OwnedChildMove', 'OwnedChildOwners', 'OwnedChildFamily', 'VirtualTree', 'VirtualParentWrites', 'VirtualTreeFacts', 'VirtualEdges', 'VirtualNodes', 'VirtualLevels', 'VirtualPrepare', 'VirtualReparent', 'VirtualFirstHit', 'VirtualFirstHitRow', 'VirtualFirstHitResume', 'VirtualCompleted', 'VirtualHeadTests', 'VirtualHeadInsert', 'VirtualHeadDelete', 'VirtualHeadProgram', 'VirtualNodeRemoval', 'VirtualProjection', 'VirtualCleanupStep', 'VirtualCleanupInvariant', 'VirtualCleanupRun', 'VirtualOldRanks', 'SelectiveDeadFields', 'VirtualBeforeCleanup', 'VirtualCleanupInput', 'VirtualSelectiveFields', 'VirtualCore', 'VirtualUpdate', 'VirtualDiscovery', 'VirtualDiscoveryReady', 'VirtualDiscoveryRow', 'VirtualDiscoveryGraph', 'VirtualDiscoveryRun', 'VirtualTreeInit', 'VirtualInit', 'VirtualFreshLeaf', 'VirtualLevelCore', 'VirtualRawUpdate', 'CleanupBuckets', 'CleanupBucketIndex', 'CleanupBucketOrder', 'CleanupResidue', 'CleanupBucketInput', 'CleanupPositionFrame', 'CleanupPositionJoin', 'DeferredGlobal', 'DeferredOrder', 'DeferredRank', 'DeferredPrefix', 'VirtualPositionFrame', 'CleanupFilterSafety', 'BucketTail', 'BucketFields', 'BucketUpdate', 'BucketRawUpdate', 'CircularStore', 'CircularProgram', 'CircularEdits', 'CircularAppend', 'CircularRemove', 'CircularFrame', 'CircularFamily', 'CircularTransfer', 'CircularNull', 'CircularIndex', 'CircularIndexAppend', 'CircularIndexErase', 'CircularIndexTransfer', 'CircularIndexValues', 'CircularRelation', 'CircularOwnership', 'CircularIndexInit', 'CircularTree', 'CircularTreeEdges', 'CircularTreeNodes', 'CircularTreeLevels', 'CircularTreePrepare', 'CircularTreeReparent', 'CircularDiscovery', 'CircularDiscoveryRow', 'CircularDiscoveryRun', 'CircularTreeInit', 'CircularCore', 'CircularInit', 'CircularLevelCore', 'CircularFirstHit', 'CircularFirstHitRow', 'CircularFirstHitResume', 'CircularHeadTests', 'CircularHeadInsert', 'CircularHeadDelete', 'CircularHeadProgram', 'CircularCleanupStep', 'CircularCleanupRun', 'CircularBeforeCleanup', 'CircularPositionFrame', 'CircularBucketTail', 'CircularBucketFields', 'CircularBucketUpdate', 'CircularRawUpdate', 'TranspositionValidity', 'ClassicalLabels', 'RootedLabels', 'ComponentCut', 'ComponentOrders', 'EqualLabels', 'SelectionSlices', 'RecordedSubtree', 'PopSlice', 'SliceProjection', 'LabelClasses', 'PopValidity', 'SelectedStamps', 'SliceMarks', 'NoPopEvent', 'SliceMarkCorrect', 'SliceMarkRoot', 'SliceMarkProgram', 'SliceMarkBound', 'SpanAnnotation', 'SpanLocations', 'GenericForest', 'SpanForest', 'ForestSound', 'ForestFamily', 'RootForm', 'ForestRange', 'RootProgram', 'ForestIntervals', 'ForestStructure', 'ForestMapping', 'ForestMeaning', 'ProjectionProgram', 'ProjectionCorrect', 'ProjectionCost', 'LeafConvention', 'SeparationGraphs', 'StarGraph', 'StarCount', 'StarEnumeration', 'StarTree', 'StarWalk', 'StarWalkCost', 'IndexedPrepend', 'IndexedRead', 'RootIdentity', 'TreeBagCompare', 'TreeGather', 'FringeOutput', 'IndexedFocus', 'TreeCompare', 'CertificateFocus', 'StoredExtract', 'TreeWeight', 'StoredFocus', 'StoredSize', 'NamedReplay', 'GraphMeasure', 'NamedInitial', 'RootHeader', 'StoredReadModel', 'NamedVerifier', 'VerifierOrder', 'VerifierProjection', 'VerifierSuite', 'CandidateTree', 'RawMapCheck', 'CandidateForget', 'CandidatePopulate', 'CandidateCollect', 'CandidateRest', 'CandidateIds', 'CandidateCaches', 'CandidateCertificate', 'CandidateBounds', 'All']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def declarations(source):
    namespaces = re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$', source, re.M)
    assert len(namespaces) == 1, namespaces
    result = {}
    for match in re.finditer(r"^theorem ([A-Za-z0-9_'.]+)(?=\s|\()", source, re.M):
        end = source.index(':=', match.end())
        name = namespaces[0] + '.' + match[1]
        assert name not in result
        result[name] = source[match.start():end].strip()
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--checker', help='Defaults to leanchecker from the Lean sysroot.')
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    memory_budget = require_memory_budget()
    target = args.output.resolve()
    target.parent.mkdir(parents=True, exist_ok=True)
    assert (HERE/'lean-toolchain').read_text().strip() == PIN
    sources, names, statements, dependencies = {}, [], {}, {}
    for module in MODULES:
        path = HERE/(module+'.lean')
        source = path.read_text(encoding='utf-8')
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque)\b|'
            r'\b(run_elab|elab|macro|syntax|implemented_by|extern)\b|debug\.', source), module
        imports = re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', source, re.M)
        assert set(imports) <= set(MODULES) | {'Std'}, (module, imports)
        dependencies[module] = set(imports) & (set(MODULES) - {'All'})
        sources['bfs/formal/'+path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
        if module != 'All':
            ds = declarations(source)
            assert not set(ds) & set(statements)
            names.extend(ds)
            statements.update({n:dict(module=module, statement=s) for n,s in ds.items()})
    for name in ('lean-toolchain','check.py','resource_limits.py'):
        sources['bfs/formal/'+name] = hashlib.sha256((HERE/name).read_bytes()).hexdigest()
    assert len(names) == len(set(names)) and len(names) > 100
    build = Path(tempfile.mkdtemp(prefix='.lean_check_', dir=target.parent)).resolve()
    assert build.is_relative_to(target.parent) and build != target.parent
    env = dict(os.environ, LEAN_PATH=str(build))
    def call(exe, *tail):
        command = lean_command(exe, *tail) if Path(str(exe)).stem.casefold() in ('lean', 'elan') else [str(exe), *tail]
        p = subprocess.run(command, cwd=build, env=env, capture_output=True,
                           encoding='utf-8', errors='replace')
        if p.returncode:
            raise RuntimeError(f'{exe} {tail}: exit {p.returncode}\n{p.stdout}{p.stderr}')
        return p.stdout + p.stderr
    try:
        shutil.copy2(HERE/'lean-toolchain', build/'lean-toolchain')
        version = call(args.lean, '--version').strip()
        assert 'version 4.35.0-rc3,' in version, version
        sysroot = Path(call(args.lean, '--print-prefix').strip())
        checker = Path(args.checker) if args.checker else sysroot/'bin'/('leanchecker.exe' if os.name == 'nt' else 'leanchecker')
        assert checker.is_file(), checker
        logs = []
        for module in MODULES:
            shutil.copy2(HERE/(module+'.lean'), build/(module+'.lean'))
            logs.append(call(args.lean, '-DwarningAsError=true', '-o', module+'.olean', module+'.lean'))
            print('Compiled', module, flush=True)
        axioms, audit_logs, type_logs, batches = {}, [], [], []
        for module in MODULES:
            module_names = [n for n in names if statements[n]['module'] == module]
            if not module_names:
                continue
            for offset in range(0, len(module_names), 8):
                chunk = module_names[offset:offset+8]
                audit = 'import '+module+'\n' + ''.join('#print axioms '+n+'\n' for n in chunk)
                (build/'Audit.lean').write_text(audit,encoding='utf-8')
                output = call(args.lean, '-DwarningAsError=true', 'Audit.lean')
                audit_logs.append(output)
                for name in chunk:
                    pattern = "'" + re.escape(name) + r"' (?:depends on axioms: \[([^]]*)\]|(does not depend on any axioms))"
                    found = re.findall(pattern, output)
                    assert len(found) == 1, (name, output)
                    deps = [x.strip() for x in found[0][0].split(',') if x.strip()]
                    assert set(deps) <= ALLOWED_AXIOMS, (name,deps)
                    assert name not in axioms
                    axioms[name] = deps
                type_source = 'import '+module+'\nset_option format.width 140\n' + ''.join('#check @'+n+'\n' for n in chunk)
                (build/'Types.lean').write_text(type_source,encoding='utf-8')
                type_logs.append(call(args.lean, '-DwarningAsError=true', 'Types.lean'))
                batches.append(dict(module=module,names=chunk))
            print('Audited', module, len(module_names), flush=True)
        assert set(axioms) == set(names)
        axiom_log, literal_types = ''.join(audit_logs), ''.join(type_logs)
        used = set().union(*(dependencies[m] for m in MODULES if m != 'All'))
        roots = [m for m in MODULES if m != 'All' and m not in used]
        closure = set()
        def cover(module):
            if module not in closure:
                closure.add(module)
                for imported in dependencies[module]:
                    cover(imported)
        for module in roots:
            cover(module)
        assert closure == set(MODULES) - {'All'}
        all_source = (HERE/'All.lean').read_text(encoding='utf-8')
        assert all(re.fullmatch(r'import [A-Za-z0-9_.]+', line.strip()) for line in all_source.splitlines() if line.strip())
        print(f'Audited {len(axioms)} theorem dependencies; replaying every import closure in {len(roots)} fresh kernel environments.', flush=True)
        kernel_logs = []
        for module in roots:
            kernel_logs.append(call(checker, '--fresh', '--verbose', module))
            print('Kernel replayed', module, flush=True)
        kernel_log = ''.join(kernel_logs)
        result = dict(status='complete', lean_version=version, toolchain=PIN,
            memory_budget=memory_budget,
            modules=MODULES, theorem_count=len(axioms), sources_sha256=sources,
            source_sha256=sources['bfs/formal/Boundary.lean'], warnings_as_errors=True,
            fresh_source_build=True, axioms=axioms, statements=statements,
            compiler_output=''.join(logs), axiom_output=axiom_log,
            literal_types=literal_types,
            statement_metadata_note='The statements entries are source-header excerpts and may stop at a let binder; '
                'literal_types contains freshly compiler-printed complete theorem types.',
            axiom_audit_batches=batches,
            kernel_replay=dict(status='passed',fresh=True,roots=roots,includes_imports=True,
                covered_project_modules=sorted(closure),covers_all_project_modules=True,
                import_only_aggregator_source_compiled=True,
                output=kernel_log,independent_kernel_implementation=False),
            scope='Complete computed functional update, exact reachability, four-point/BFS transport, '
                  'stored-history and parent-map correctness, general directed instability and in-place writes, '
                  'certificate/suffix-event size, concrete indexed certificate construction, cut-target semantics, '
                  'stable grouping and the operational fringe-stage charge under the stored-input contract; '
                  'exact cell-list completion and boundary correction, composed functional update, '
                  'actual certificate intervals and reachable-leaf interpretation, shortest-distance '
                  'existence/monotonicity/parents on the reachable output without a supplied distance certificate; '
                  'shared-heap indexed list mutations with exact field-instruction charges, and '
                  'batched member transfer with split-cell correctness up to member permutation; '
                  'maintained ownership and member/outer lists, adjacency-driven grouping, '
                  'and a complete neighbor refinement pass with ordered semantics and a 40d '
                  'selected-primitive bound excluding allocation/reclamation and certificate recording; '
                  'computed indexed seeding, front removal, predecessor-based reachability and complete '
                  'indexed continuation with exact reachability, recorded-replay correspondence and '
                  'remaining-vertex/adjacency selected charge, plus a position-index prefix seen view; '
                  'persistent certificate-node storage, same-program partition/certificate pop and hit '
                  'recording with local charges, exact allocated-node footprint, stored-node size, '
                  'and memoized walks/reconstruction charges derived from actual persistent fields; '
                  'maintained cell-to-node maps including empty leaves, adjacency-driven certificate '
                  'recording, and complete stored-certificate continuation with correctness, '
                  'remaining-vertex/adjacency charge, recorded size and suffix-event bounds; '
                  'maintained completed-vertex leaf indices, exact indexed lookup for live/residue and '
                  'completed vertices, and their complete continuation with a same-program linear charge; '
                  'leaf-input preparation with actual handles and a 5s selected charge; '
                  'actual stored-handle cut targets and exact ordered fringe reconstruction including '
                  'preparation with a 21s+8e selected charge; disjoint cut-subtree node mass and '
                  'same-program subtree deletion/index clearing and root-preserving collapse; '
                  'computed cut-group collapse preserving the whole store and both leaf indices, '
                  'fresh cell slots, exact indexed-partition rebuilding, and actual stored fringe '
                  'reconstruction feeding that same cut-restoration program with charge 51s+16e+6; '
                  'actual old-partition draining with its budget derived from the old certificate, '
                  'computed named-slot seeding into the same linked stores, and a reused-store '
                  'cut-restoration procedure with exact cut semantics and charge 69s+16e+8; '
                  'indexed boundary-target discovery and same-program local node/list correction '
                  'with exact whole-history semantics and charge 13s+71, with hit/miss and ancestor '
                  'conditions derived from recorded replay; computed ordered row splicing, named '
                  'seeding and one stored cut/correct/resume program with valid complete output, '
                  'actual stored replay, both indices, node-size and selected affected-set charge; '
                  'computed initial root isolation and indexed seeding, initial stored search '
                  'with exact reachability/history/indices and a linear selected charge, '
                  'plus a ghost-free executable interface definitionally equal to StoredUpdate; '
                  'maintained selected-order links, vertex positions and size counter, actual suffix/residue '
                  'enumeration and one order/history update with canonical replay, all these invariants '
                  'and a selected affected-set charge including input and global-suffix replacement; '
                  'direct inverse-rank fields, exact absent entries outside the order, indexing coherence, '
                  'and same-program initialization/update charges including both order indices; '
                  'retained-prefix first parents and actual shortest distances, including the computed update; '
                  'an adjacency-driven indexed parent selector equal to first-hit semantics with a local charge; '
                  'actual parent/level field construction, suffix clearing and ordered writes, with '
                  'shortest-level invariants and same-program initialization/update charges; '
                  'actual child-list initialization, reverse detachment and forward attachment on a shared '
                  'link heap, with parent-derived ordering and same-program correctness/charge; '
                  'indexed level endpoints, suffix-only clearing/filling, canonical last-position and dense-level '
                  'semantics derived from stored shortest distances, with composed initialization/update charges; '
                  'the actual omitted-final-endpoint boundary convention, indexed end popping and suffix stitching '
                  'in RawLevelCore/RawLevelUpdate with same-execution selected charges; '
                  'selective changed-head and first-hit parent/level fields, derived visited/distance invariants, '
                  'newly unreachable cleanup and maintained-pipeline composition through SelectiveRawUpdate; '
                  'per-owner child occurrences with cleared removed links, arbitrary sibling order, '
                  'raw virtual-root pointers distinguished from real root edges, concrete selective '
                  'head/first-hit tree mutations and derived leaf-safe reverse cleanup, '
                  'outgoing-discovery tree initialization from the computed order, and their '
                  'whole stored-state composition with raw boundaries through VirtualRawUpdate; '
                  'computed residue bucket cleanup with deferred shared-index writes, safe deletion, '
                  'stale-position clearing and whole-update correctness/charge through BucketRawUpdate; '
                  'indexed circular lists with optional heads, fresh logical handles, exact vertex indices, '
                  'payloads, lengths and inactive null links; their observational refinement to the '
                  'reference child lists, root membership derived from the actual index, and '
                  'CircularLevelCore/CircularRawUpdate composition with the same-execution model, '
                  'certificate-size, exact bucket deletion stream and selected charge at most four '
                  'times the reference suffix-sensitive count; '
                  'classical undirected component concatenation with independently defined label '
                  'maximality, complete rooted replay and arbitrary component order; the exact '
                  'rooted transposition witness, non-equivalence and no cell classification; '
                  'exact chronological label classes and decreasing order in the actual fringe after '
                  'root selection; selection-time slices, laminarity, distinctness and root maximum; '
                  'preserved selected-cell subtrees and indexed stored root/singleton/pop formulas '
                  'with reachable intervals; exhaustive computed slice marking with linear structural counts; recursive interval annotation with exact node visits; computed ordered inclusion-tree projection with root normalization, graph-slice semantics, interval extraction, nearest proper-inclusion children, event-field erasure, conventional leaf conversion and combined linear structural charge; actual rooted-star slice sizes, exact quadratic member output, general member-output cap and a concrete copying enumerator with its same-procedure quadratic structural charge; actual recorded-star pop-chain, exact post-root start vertices, independent ancestor walks with exact quadratic visit count and same-answer memoized linear visits; exact concrete separation with computed equal slice summaries, different pivot certificates, distinguishing hit-all event, post-deletion reachability and shortest-distance divergence, exact updated orders and impossibility of a summary-only transducer; '
                  'same-execution valid-order event-tree checker, charged graph measurement and real heap/member extraction, multiplicity-aware comparison, and acceptance-linked order, every-time fringe and slice recoveries; complete finite supplied leaf/rest maps, their derived domains and residue multiplicity, charged candidate conversion and a promised-size linear selected bound; graph/rest/cache dispatch and '
                  'allocation/reclamation, total space and probabilistic representation remain outstanding; '
                  'no full Python heap refinement or complete suffix-sensitive update-time proof.')
        for name,h in sources.items():
            assert hashlib.sha256((HERE/Path(name).name).read_bytes()).hexdigest() == h, name
        target.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print(json.dumps(dict(status='complete',theorems=len(axioms),toolchain=PIN,
            fresh_kernel_replay='passed',output=str(target)),indent=2),flush=True)
    finally:
        assert build.is_relative_to(target.parent) and build.name.startswith('.lean_check_')
        shutil.rmtree(build)


if __name__ == '__main__':
    main()
