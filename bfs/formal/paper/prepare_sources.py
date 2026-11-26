"""Freeze a minimal public-module graph dependency closure for the paper model.

Legacy sources and their receipts are never edited. The migrated copies require
a fresh source/type/axiom/imported-kernel audit before receiving proof credit.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--interfaces-base',action='store_true')
    args=ap.parse_args()
    seen, order, pairs = set(), [], {}
    def visit(name):
        if name in seen:
            return
        path = FORMAL/(name+'.lean')
        if not path.is_file():
            assert name == 'Std', name
            return
        seen.add(name)
        raw = path.read_bytes()
        source = raw.decode('utf-8')
        imports = re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', source, re.M)
        for dep in imports:
            visit(dep)
        assert not source.startswith('module\n'), name
        body = re.sub(r'^import [A-Za-z0-9_.]+\s*\n', '', source, flags=re.M).lstrip('\r\n')
        migrated = ('module\n' + ''.join('public import '+n+'\n' for n in imports) +
                    '\n@[expose] public section\n\n' + body).encode('utf-8')
        assert len(migrated.splitlines()) <= 10000, name
        target = HERE/'deps'/(name+'.lean')
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(migrated)
        pairs[name] = dict(original_path=path.relative_to(FORMAL.parents[1]).as_posix(),
                           original_sha256=sha(raw), migrated_sha256=sha(migrated),
                           lines=len(migrated.splitlines()),
                           transformation='module/public-import/expose-public-section only; original body preserved')
        order.append(name)
    visit('CircularRawUpdate')
    for root in ['ProjectionCost','StarEnumeration','CandidateCertificate','CandidateBounds','ComponentOrders']:
        visit(root)
    root_names = ['PaperDegrees', 'PaperLexCore', 'PaperPointerModel', 'PaperPointerOps',
                  'PaperRankOps', 'PaperRankGraph', 'PaperPositionOps', 'PaperPositionGraph',
                  'PaperReplayAgreement', 'PaperInertState', 'PaperFrontend', 'PaperRegisteredSequence',
                  'PaperRegistrationHistory', 'PaperRegisterMembers', 'PaperRegistrationPartition',
                  'PaperRegistrationTail', 'PaperStoredRegistration', 'PaperCacheWalk',
                  'PaperCacheNormalize', 'PaperCachedInitialize', 'PaperHeapFrame',
                  'PaperCutFrame', 'PaperBoundaryFrame', 'PaperResumeFrame',
                  'PaperCacheEvents', 'PaperCacheAscent', 'PaperCachePath', 'PaperCachedRepair',
                  'PaperGraphSupport', 'PaperEndpointRegistration', 'PaperCachedFrontend', 'PaperGrowingSequence']
    root_names += ['PaperInterfaceBase']
    if not args.interfaces_base:
        root_names += ['PaperProjectionMachine','PaperComponentPath','PaperProjection']
        root_names += ['PaperVerifierMeter','PaperVerifierCompare','PaperVerifierMaps',
                       'PaperVerifierCandidate','PaperVerifierRecovery','PaperVerifierSurface']
        root_names += ['PaperRecordingLinks','PaperRecordingCells','PaperRecordingFront',
                       'PaperRecordingGroups','PaperRecordingStep','PaperRecordingSeed','PaperRecordingExtract',
                       'PaperRecordingRun','PaperRecordingRecord','PaperRecordedVerifier']
        root_names += ['PaperLeafReach','PaperLeafStep','PaperLeafFinish',
                       'PaperReclaim','PaperCutPreparation']
        root_names += ['PaperFringeWalk','PaperFringeReconstruct','PaperBoundaryRows',
                       'PaperBoundaryLocate','PaperBoundarySplice','PaperBoundarySurgery',
                       'PaperBoundaryRebuild','PaperPrefixView','PaperStoredComposition']
        root_names += ['PaperOuterModel','PaperActiveRead','PaperActiveOrder','PaperActiveCore',
                       'PaperChildIndex','PaperTreeEdits','PaperTreeHeads','PaperFirstHit',
                       'PaperBucketProgram','PaperBoundaryProgram','PaperActiveGraph','PaperActiveCache']
        root_names += ['PaperInitialSearch', 'PaperInitialTree', 'PaperInitialIndex', 'PaperInitialization', 'PaperRegistrationProgram', 'PaperEntryProgram', 'PaperGraphIndex', 'PaperGraphRead', 'PaperAllEntry']
        root_names += ['PaperHashPermutation', 'PaperHashWords', 'PaperHashOdd', 'PaperHashSums', 'PaperHashMultiplyShift', 'PaperHashDyadic', 'PaperHashCount', 'PaperHashUniversal', 'PaperHashBuckets', 'PaperHashChain', 'PaperHashMean', 'PaperHashHistory']
        root_names += ['PaperAffineHash', 'PaperLinearCursor', 'PaperBucketRows', 'PaperLinearResize', 'PaperLinearPolicy']
        root_names += ['PaperRowLookup', 'PaperRowCounter', 'PaperRowUpdate', 'PaperAffineQuery', 'PaperLinearRequest', 'PaperLinearDictionary', 'PaperLinearHistory']
    if not args.interfaces_base:
        root_names += ['PaperWordKeys', 'PaperWordStore', 'PaperDictionarySegment', 'PaperChildWordModel', 'PaperChildWordProgram', 'PaperChildWordCost']
    if not args.interfaces_base:
        root_names += ['PaperRequestProgram', 'PaperRequestCorrect', 'PaperRequestMean', 'PaperPositionWordModel', 'PaperPositionWordProgram', 'PaperPositionWordGraph']
    if not args.interfaces_base:
        root_names += ['PaperRequestBind', 'PaperIndexedWordModel', 'PaperIndexedWordProgram', 'PaperIndexedWordCompose', 'PaperIndexedWordTransport', 'PaperIndexedWordCost']
    if not args.interfaces_base:
        root_names += ['PaperIndexedWordFrame', 'PaperMemberWordModel', 'PaperMemberWordLinks', 'PaperMemberWordProgram', 'PaperMemberWordCorrect', 'PaperMemberWordLoops', 'PaperMemberWordEmpty', 'PaperMemberWordCost']
    if not args.interfaces_base:
        root_names += ['PaperOuterWordModel', 'PaperOuterWordProgram', 'PaperOuterWordCost']
    if not args.interfaces_base:
        root_names += ['PaperCellWordRange', 'PaperFrontWordModel', 'PaperFrontWordRead', 'PaperFrontWordPop', 'PaperFrontWordFocus', 'PaperFrontWordCost']
    if not args.interfaces_base:
        root_names += ['PaperCertificateWord', 'PaperCellMapWord']
    if not args.interfaces_base:
        root_names += ['PaperMachineFrame', 'PaperMachineWord', 'PaperMachineWordLoop']
    if not args.interfaces_base:
        root_names += ['PaperGroupingArena', 'PaperGroupingWordModel', 'PaperGroupingWordProgram', 'PaperGroupingWord', 'PaperGroupingSource', 'PaperGroupingCollect', 'PaperRefineWord']
    if not args.interfaces_base:
        root_names += ['PaperRecordingWordSource', 'PaperRecordingWordGraph', 'PaperRecordingWordFrame', 'PaperRecordingWordStep', 'PaperRecordingWordReplay', 'PaperRecordingWordHeader', 'PaperRecordingWordSeed', 'PaperRecordingWordSearch']
    if not args.interfaces_base:
        root_names += ['PaperExtractionWordDomain', 'PaperExtractionWordMembers', 'PaperExtractionWordRead', 'PaperExtractionWordCorrect']
    if not args.interfaces_base:
        root_names += ['PaperRecordWordMeasure', 'PaperRecordWordDomain', 'PaperRecordWordSearch', 'PaperRecordWordProgram', 'PaperRecordWordMean']
    if not args.interfaces_base:
        root_names += ['PaperVerifierWordSource']
        root_names += ['PaperVerifierWordTable', 'PaperVerifierWordReset', 'PaperVerifierWordBuild', 'PaperVerifierWordConsume', 'PaperVerifierWordBag', 'PaperVerifierWordCompare']
    if not args.interfaces_base:
        root_names += ['PaperVerifierWriteScope', 'PaperVerifierCountFrames', 'PaperVerifierMapSource', 'PaperVerifierMapInit', 'PaperVerifierMapBasic', 'PaperVerifierMapAgrees', 'PaperVerifierMapCheck', 'PaperVerifierIdentitySource', 'PaperVerifierIdentityScan', 'PaperVerifierIdentityWord']
    if not args.interfaces_base:
        root_names += ['PaperVerifierNullable', 'PaperVerifierRestWord', 'PaperVerifierPopulateSource', 'PaperVerifierPopulateModel', 'PaperVerifierPopulateCell', 'PaperVerifierPopulateWord', 'PaperVerifierPopulateInit', 'PaperVerifierMapFrames', 'PaperVerifierCacheSource', 'PaperVerifierCacheWord']
    if not args.interfaces_base:
        root_names += ['PaperVerifierReplayFields', 'PaperVerifierRecordedDomain', 'PaperVerifierRecordedSource', 'PaperVerifierRecordedFinish', 'PaperVerifierRecordedWord', 'PaperVerifierRecordedMean', 'PaperVerifierRecordedAcceptance']
    if not args.interfaces_base:
        root_names += ['PaperPartitionMass', 'PaperPartitionOutput']
    if not args.interfaces_base:
        root_names += ['PaperCacheWordSource', 'PaperCacheWordWalk', 'PaperCacheWordMean', 'PaperCacheWordSuffix']
    if not args.interfaces_base:
        root_names += ['PaperCacheNormSource', 'PaperCacheNormInstall', 'PaperCacheNormWord', 'PaperCacheNormMean']
    if not args.interfaces_base:
        root_names += ['PaperRowPointerDomain', 'PaperRowWordModel', 'PaperRowWordProgram', 'PaperRowWordMean']
    if not args.interfaces_base:
        root_names += ['PaperRowReadNative', 'PaperRowReadWord', 'PaperRowQueryWord', 'PaperRowReadJoin']
    if not args.interfaces_base:
        root_names += ['PaperDynamicScalar', 'PaperScalarMaintenance', 'PaperPrefixScanWord', 'PaperNeighborScanWord']
    if not args.interfaces_base:
        root_names += ['PaperTreeWordState', 'PaperTreeWordSource', 'PaperTreeNodeWord', 'PaperTreeEdgeWord']
    if not args.interfaces_base:
        root_names += ['PaperTreeCallGrowth', 'PaperTreeReadWord', 'PaperTreePrepareSource', 'PaperTreePrepareWord']
    if not args.interfaces_base:
        root_names += ['PaperTreeControllerSource', 'PaperTreeReparentWord', 'PaperTreeControllerWord']
    if not args.interfaces_base:
        root_names += ['PaperFirstHitWordState', 'PaperFirstHitFlagsWord', 'PaperFirstHitPositionJoin', 'PaperFirstHitSettledWord', 'PaperFirstHitRowSource', 'PaperFirstHitStepWord', 'PaperFirstHitRowWord']
    modules = order + root_names
    source_files = {n: HERE/('deps/'+n+'.lean' if n in pairs else n+'.lean') for n in modules}
    names = {}
    for module, path in source_files.items():
        source = path.read_text(encoding='utf-8')
        namespaces = re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$', source, re.M)
        assert len(namespaces) == 1, (module, namespaces)
        names[module] = [namespaces[0]+'.'+n for n in
                         re.findall(r"^theorem ([A-Za-z0-9_'.]+)(?=\s|\()", source, re.M)]
        assert len(source.splitlines()) <= 10000
    manifest = dict(schema_version=1, toolchain='leanprover/lean4:v4.35.0-rc3',
                    task=('S02.interfaces BASE ONLY: fresh body-preserving mathematical projection/verifier/component imports, without the new projection cost program' if args.interfaces_base else 'S03.maintenance / S04.expectation: Actual lazy visited/hit guards use stored position/cutoff and suffix marks with no retained-prefix materialization. Settled-parent queries use actual raw-parent/root replies and the position at the returned parent. Actual flag writes preserve full tree/native state. The SAME full first-hit step threads queries, accepted full assignment and hit writes, deriving exact original state, source field correctness, validity, pivot presence/level frame, complete post models/cursors/representation/native memory, word closure, record growth and full retained-seed mean. The complete adjacency row iterates actual steps and derives every intermediate invariant/capacity/frontier/increment domain, exact original output, full source row projection, actual growth and degree-linear complete mean. Every candidate is charged; no desired next state, cost, scan multiplicity or fresh-layout independence is assumed. Typed position-query interface separates actual reply/state/mean transport; original 17 failed-card targets are preserved after the recorded six-attempt strategy review. All 598 prior module bytes and seven whole-claim closures are preserved. Outer suffix/marks/reset/stored graph-row join, head/boundary, SAME active/all-entry, global history domains/model space, corrected components, ordinary BFS and S08 remain open. No host-runtime/backend requirement.'),
                    claim_ids=['LEX:thm:correct','LEX:thm:complexity','LEX:complexity:probability','LEX:lem:fringe','LEX:lem:correction','LEX:lem:events','LEX:lem:size','LEX:extra:reclamation','LEX:extra:child_index','LEX:extra:cache','LEX:lem:noop','LEX:extra:mixed_sequences','LEX:extra:registration','LEX:prop:verify','LEX:prop:proj','LEX:lem:undirected','LEX:extra:component_updates'],
                    dependency_order=modules, source_pairs=pairs,
                    sources={n: dict(path=p.relative_to(HERE).as_posix(),sha256=sha(p.read_bytes())) for n,p in source_files.items()},
                    theorem_names=names, roots=['PaperLexCore','PaperPointerOps','PaperRankGraph','PaperPositionGraph','PaperRegisteredSequence','PaperRegisterMembers','PaperStoredRegistration','PaperCachedInitialize','PaperResumeFrame','PaperCachedRepair','PaperGrowingSequence','PaperInterfaceBase']+([] if args.interfaces_base else ['PaperProjection','PaperVerifierSurface','PaperRecordedVerifier','PaperCutPreparation','PaperStoredComposition','PaperActiveCache','PaperAllEntry','PaperHashHistory','PaperLinearPolicy','PaperLinearHistory','PaperChildWordCost','PaperPositionWordGraph','PaperIndexedWordCost','PaperMemberWordCost','PaperOuterWordCost','PaperFrontWordCost','PaperCellMapWord','PaperMachineWordLoop','PaperRefineWord','PaperRecordingWordSearch','PaperExtractionWordCorrect','PaperRecordWordMean','PaperVerifierWordCompare','PaperVerifierMapCheck','PaperVerifierIdentityWord','PaperVerifierCountFrames','PaperVerifierCacheWord','PaperVerifierRestWord','PaperVerifierPopulateInit','PaperVerifierRecordedAcceptance','PaperPartitionOutput','PaperCacheWordSuffix','PaperCacheNormMean','PaperRowWordMean','PaperRowReadJoin','PaperNeighborScanWord','PaperTreeEdgeWord','PaperTreePrepareWord','PaperTreeControllerWord','PaperFirstHitRowWord']),
                    interfaces_base_only=args.interfaces_base,
                    migration_verified=False, proof_credit_until_fresh_audit=0,
                    full_expected_runtime_proved=False, whole_paper_verified=False)
    (HERE/'sources.json').write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(dependencies=len(order),new_modules=len(root_names),
                         old_theorems=sum(len(names[n]) for n in order),
                         new_theorems=sum(len(names[n]) for n in root_names))))


if __name__ == '__main__':
    main()
