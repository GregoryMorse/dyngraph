"""Prepare and operate one bounded public-module BFS proof check."""
from pathlib import Path
import hashlib, json, re, shlex, shutil, subprocess, sys, zipfile

H = Path(__file__).resolve().parent
ROOT = H.parents[2]
sys.path.insert(0, str(ROOT / 'bfs/formal'))
from resource_limits import require_memory_budget
require_memory_budget()

def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))

def write(path, value):
    path.write_text(json.dumps(value, indent=2)+'\n', encoding='utf-8')

def sha(data):
    return hashlib.sha256(data).hexdigest()

mode, n = sys.argv[1], int(sys.argv[2])
active_handoff = read(H/'PLANNING_HANDOFF.json')
active_card = read(ROOT/active_handoff['active_proof_card'])
assert mode in ['prepare', 'launch', 'observe', 'retrieve'] and 734 <= n <= active_card['attempt_range'][1]
out = H / f'R11_public_component_{n}'
opts = ['-o', 'BatchMode=yes', '-o', 'StrictHostKeyChecking=yes', '-o', 'ConnectTimeout=12', '-o', 'ForwardAgent=no']

def run_external(*args, **kwargs):
    from evidence_storage import release_history_reader
    release_history_reader()
    return subprocess.run(*args, **kwargs)


def remote(code):
    r = run_external(['ssh', *opts, '157.181.172.111', 'python3 -c '+shlex.quote(code)],
                       check=True, capture_output=True, text=True, timeout=60)
    return json.loads(r.stdout)

if mode == 'prepare':
    component = sys.argv[3]
    assert component in ['hash', 'stack', 'framed', 'lookup_step', 'guard', 'lookup_loop', 'runtime', 'query', 'mutation', 'put', 'payload', 'bank_front', 'unlink_round', 'unlink_diagnostic', 'unlink_cost_diagnostic', 'depth', 'descent', 'resume', 'unwind', 'bank_unlink', 'erase_front', 'owned_front', 'input', 'context_counter', 'bank_frame', 'materialized', 'owned_unlink', 'protected_unlink', 'erase_inside', 'owned_erase', 'frame_finish', 'owned_put', 'dual_transfer', 'core_body', 'core_entry', 'step_dispatch', 'producer', 'frame_preparation', 'ready_frontend', 'complete_step', 'initialized_history', 'constructed_start', 'costed_start','history_charge','budget_work','controller_branch','ram_lookup_loop','ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation']
    h = read(H / 'PLANNING_HANDOFF.json'); card = read(ROOT / h['active_proof_card'])
    lo, hi = card['attempt_range']
    assert lo <= n <= hi and card['attempts_launched'] == list(range(lo, n))
    assert len(card['deliverables']) == 6 and card['latest_accepted_substep_attempt'] == 641
    current = H / 'CURRENT_PUBLIC_SOURCE.json'
    if current.exists():
        base = read(current)
        archive = ROOT / base['source_archive']; cache_report = ROOT / base['cache_report']
        dependencies = base['modules']; names = base['theorem_names']; hashes = base['source_sha256']
        cache_folder = base['remote_folder']; cache_driver = base['remote_driver']; cache_driver_hash = base['driver_sha256']
        cache_report_name = base['remote_report']; parent_validation = base['validation']
    else:
        assert component == 'hash'
        validation = H / 'R11_module_migration_733_full/validation.json'
        assert read(validation)['dependency_migration_compilation_passed']
        migrated = read(H / 'R11_module_migration_733_full/manifest.json')
        archive = H / 'R11_module_migration_733_full/sources.zip'
        cache_report = H / 'R11_module_migration_733_full/dependency_cache_inventory.json'
        dependencies = migrated['dependency_order']; names = dict(migrated['checked_theorems'])
        hashes = {m: p['migrated_sha256'] for m, p in migrated['source_pairs'].items()}
        cache_launch = read(H / 'R06_R11_remote_733_launch.json')
        cache_folder = cache_launch['folder']; cache_driver = 'run_r06_r11_remote_733.py'; cache_driver_hash = cache_launch['driver_sha256']
        cache_report_name = cache_report.name; parent_validation = validation.relative_to(ROOT).as_posix()
    cached = read(cache_report)
    configurations={
        'ram_preparation':('C02_preparation_drafts_2026-11-05',['WordHashCommonBackendRAMWordContinuation', 'WordHashCommonBackendRAMPreparationTest', 'WordHashCommonBackendRAMPreparationDecision', 'WordHashCommonBackendRAMFrameReturnCost', 'WordHashCommonBackendRAMPreparationLoad', 'WordHashCommonBackendRAMDiscardReads', 'WordHashCommonBackendRAMReservationProgram', 'WordHashCommonBackendRAMPreparationFinish', 'WordHashCommonBackendRAMPreparationInner', 'WordHashCommonBackendRAMPreparationCore', 'WordHashCommonBackendRAMPreparationProgram'],33),
        'ram_producer':('C02_producer_drafts_2026-11-05',['WordHashCommonBackendRAMWordTransfer', 'WordHashCommonBackendRAMDynamicCopy', 'WordHashCommonBackendRAMProducerStages', 'WordHashCommonBackendRAMCandidateCompute', 'WordHashCommonBackendRAMReadList', 'WordHashCommonBackendRAMCandidateView', 'WordHashCommonBackendRAMCandidateProgram', 'WordHashCommonBackendRAMProducerProgram'],30),
        'ram_frame_control':('C02_frame_control_drafts_2026-11-05',['WordHashCommonBackendRAMNativeInput', 'WordHashCommonBackendRAMNativeFrame', 'WordHashCommonBackendRAMOutputContinuation', 'WordHashCommonBackendRAMSelectorProgram', 'WordHashCommonBackendRAMFrameReturnProgram', 'WordHashCommonBackendRAMRejectedProgram'],29),
        'ram_observation':('C02_observation_drafts_2026-11-05',['WordHashCommonBackendRAMOutputMachine', 'WordHashCommonBackendRAMOutputProgram', 'WordHashCommonBackendRAMWordCapture', 'WordHashCommonBackendRAMFrameSnapshot', 'WordHashCommonBackendRAMDecisionStages', 'WordHashCommonBackendRAMDecisionProgram'],37),
        'ram_unlink_controller':('C02_unlink_loop_drafts_2026-11-05',['WordHashCommonBackendRAMConditionalCycle', 'WordHashCommonBackendRAMResumeTemplate', 'WordHashCommonBackendRAMResumeProgram', 'WordHashCommonBackendRAMUnlinkDescentCycle', 'WordHashCommonBackendRAMUnwindComposition', 'WordHashCommonBackendRAMUnwindCycle', 'WordHashCommonBackendRAMControlLift', 'WordHashCommonBackendRAMUnlinkRounds', 'WordHashCommonBackendRAMEdgeLoop', 'WordHashCommonBackendRAMUnlinkController'],63),
        'ram_unlink_advance':('C02_unlink_control_drafts_2026-11-05',[
            'WordHashCommonBackendRAMWordBranch','WordHashCommonBackendRAMUnlinkTemplate',
            'WordHashCommonBackendRAMUnlinkFlowMap','WordHashCommonBackendRAMUnlinkLeaves',
            'WordHashCommonBackendRAMUnlinkAdvance'],15),
        'ram_lookup_factored':('C02_lookup_factored_drafts_2026-11-05',[
            'WordHashCommonBackendRAMLookupComposition','WordHashCommonBackendRAMLookupObservation',
            'WordHashCommonBackendRAMLookupSpecialization','WordHashCommonBackendRAMLookupCycle','WordHashCommonBackendRAMLookupRound',
            'WordHashCommonBackendRAMLookupController'],17),
        'ram_lookup_loop':('C02_lookup_loop_drafts_2026-11-05',[
            'WordHashCommonBackendRAMLookupComposition','WordHashCommonBackendRAMLookupObservation',
            'WordHashCommonBackendRAMLookupSpecialization','WordHashCommonBackendRAMLookupCycle','WordHashCommonBackendRAMLookupRound',
            'WordHashCommonBackendRAMLookupController'],15),
        'controller_branch':('C02_controller_branch_drafts_2026-11-05',[
            'WordHashCommonBackendRAMGuardBranch','WordHashCommonBackendRAMLookupAdvance'],5),
        'budget_work':('C02_budget_work_drafts_2026-11-05',[
            'WordHashCommonBackendCPUBudgetPut','WordHashCommonBackendCPUBudgetErase','WordHashCommonBackendCPUBudgetDual',
            'WordHashCommonBackendCPUBudgetCore','WordHashCommonBackendCPUBudgetStep',
            'WordHashCommonBackendCPUHistoryABIWork','WordHashCommonBackendCPUResidentABIWork'],43),
        'history_charge':('R11_native_cpu_history_charge_drafts_2026-11-05',[
            'WordHashCommonBackendCPUHistoryProfile','WordHashCommonBackendCPUHistoryBudget',
            'WordHashCommonBackendCPUInitializedProfile','WordHashCommonBackendCPUResidentProfile'],10),
        'costed_start':('R11_native_cpu_costed_start_drafts_2026-11-05',[
            'WordHashCommonColdRuntime','WordHashCommonLoaderRuntime','WordHashCommonROMSetupRuntime','WordHashCommonLiteralWrites',
            'WordHashCommonBackendCPUStartupView','WordHashCommonBackendCPUCostedStart','WordHashCommonBackendCPUCostedHistory'],28),
        'constructed_start':('R11_native_cpu_constructed_start_drafts_2026-11-05',[
            'WordHashCommonInputMemory','WordHashCommonBackendCPUInitialView','WordHashCommonBackendCPUConstructedState',
            'WordHashCommonBackendCPUColdHistory','WordHashCommonBackendCPUResidentHistory'],18),
        'initialized_history':('R11_native_cpu_initialize_drafts_2026-11-05',[
            'WordHashCommonBackendCPUInitializePrepared','WordHashCommonBackendCPUInitializeBody','WordHashCommonBackendCPUInitializeResult',
            'WordHashCommonBackendCPUInitializeSeed','WordHashCommonBackendCPUInitializeInner','WordHashCommonBackendCPUInitializeRaw',
            'WordHashCommonBackendCPUInitializeReturn','WordHashCommonBackendCPUInitializeFull','WordHashCommonBackendCPUInitializeContinuation',
            'WordHashCommonBackendCPUInitializedHistory'],24),
        'complete_step':('R11_native_cpu_whole_step_drafts_2026-11-05',[
            'WordHashCommonBackendCPUCompleteStep','WordHashCommonBackendCPUCompleteCall',
            'WordHashCommonBackendCPUCompleteContinuation','WordHashCommonBackendCPUCompleteHistory'],10),
        'ready_frontend':('R11_native_cpu_ready_drafts_2026-11-05',[
            'WordHashCommonBackendCPUReturnStack','WordHashCommonBackendCPUBirthInner','WordHashCommonBackendCPUBirth',
            'WordHashCommonBackendCPUMetadataPrepared','WordHashCommonBackendCPUMetadataBody','WordHashCommonBackendCPUMetadataResult',
            'WordHashCommonBackendCPUProtectedMetadata','WordHashCommonBackendCPUInstall','WordHashCommonBackendCPUReadyTail',
            'WordHashCommonBackendCPUReadyResume','WordHashCommonBackendCPUReady','WordHashCommonBackendCPUReadyCaptured',
            'WordHashCommonBackendCPUFrontend'],29),
        'frame_preparation':('R11_native_cpu_preparation_drafts_2026-11-05',[
            'WordHashCommonBackendCPUReadFields','WordHashCommonBackendCPUFrameRead','WordHashCommonBackendCPUCurrentFramePrepared',
            'WordHashCommonBackendCPUCurrentFrame','WordHashCommonBackendCPUCurrentFrameResult','WordHashCommonBackendCPUFrameReturn',
            'WordHashCommonBackendCPUComputedGuard','WordHashCommonBackendCPUPreparationCode','WordHashCommonBackendCPUPreparationTest',
            'WordHashCommonBackendCPUPreparationDecision','WordHashCommonBackendCPUTargetChoice','WordHashCommonBackendCPUPreparationLoad',
            'WordHashCommonBackendCPUReservationCode','WordHashCommonBackendCPUReservationView','WordHashCommonBackendCPUReservation',
            'WordHashCommonBackendCPUPreparationFinish','WordHashCommonBackendCPUPreparationInner','WordHashCommonBackendCPUFramePreparation'],54),
        'producer':('R11_native_cpu_producer_drafts_2026-11-05',[
            'WordHashCommonBackendCPUArithmeticCode','WordHashCommonBackendCPUOwnedArithmetic','WordHashCommonBackendCPUWordRead',
            'WordHashCommonBackendCPUOwnedGuard','WordHashCommonBackendCPUDecision','WordHashCommonBackendCPUArithmeticList',
            'WordHashCommonBackendCPUOptionStack','WordHashCommonBackendCPUSelectorCode','WordHashCommonBackendCPUSelector',
            'WordHashCommonBackendCPUCandidateCode','WordHashCommonBackendCPUCandidateGuard','WordHashCommonBackendCPUCandidateCompute',
            'WordHashCommonBackendCPUCandidateView','WordHashCommonBackendCPUCandidateResult','WordHashCommonBackendCPUCandidate',
            'WordHashCommonBackendCPUOptionBind','WordHashCommonBackendCPUProducer','WordHashCommonBackendCPUProducerStart'],48),
        'step_dispatch':('R11_native_cpu_frontend_entry_drafts_2026-11-05',[
            'WordHashCommonBackendCPUOwnedArguments','WordHashCommonBackendCPUOwnedIngress','WordHashCommonBackendCPUStepEnter',
            'WordHashCommonBackendCPURawCaller','WordHashCommonBackendCPURawCaptured','WordHashCommonBackendCPUProducerPrefix',
            'WordHashCommonBackendCPUOwnedMarshal','WordHashCommonBackendCPUCoreCall','WordHashCommonBackendCPUProtectedCore',
            'WordHashCommonBackendCPUReturnInput','WordHashCommonBackendCPUReturn','WordHashCommonBackendCPUOwnedCommit',
            'WordHashCommonBackendCPUProtectedFinish','WordHashCommonBackendCPUAccepted','WordHashCommonBackendCPURejected','WordHashCommonBackendCPUDispatch'],37),
        'hash':('R11_native_cpu_hash_caller_drafts_2026-11-04',['WordHashCommonBackendCPUOperands','WordHashCommonBackendCPUHashCaller'],16),
        'stack':('R11_native_cpu_stack_drafts_2026-11-04',['WordHashCommonBackendCPUStackOps','WordHashCommonBackendCPUStackCode','WordHashCommonBackendCPUCallbackCore'],23),
        'framed':('R11_native_cpu_framed_drafts_2026-11-04',['WordHashCommonBackendCPUStackLists','WordHashCommonBackendCPUCallbackStack','WordHashCommonBackendCPUFramedCall'],15),
        'lookup_step':('R11_native_cpu_lookup_drafts_2026-11-04',['WordHashCommonBackendCPUInstructionSequence','WordHashCommonBackendCPULookupStep'],7),
        'guard':('R11_native_cpu_guard_drafts_2026-11-04',['WordHashCommonBackendCPUGuard'],6),
        'lookup_loop':('R11_native_cpu_lookup_loop_drafts_2026-11-04',['WordHashCommonBackendCPUControlLiteral','WordHashCommonBackendCPULookupRound','WordHashCommonBackendCPUFuelLoop','WordHashCommonBackendCPUFuelLoopRefinement','WordHashCommonBackendCPULookupLoop','WordHashCommonBackendCPULookupEquation'],16),
        'runtime':('R11_native_cpu_runtime_drafts_2026-11-04',['WordHashCommonBackendCPUStateLoop','WordHashCommonPrimitiveRuntime','WordHashCommonROMRuntime','WordHashCommonROMNativeRuntime','WordHashCommonBackendCPUTargetRuntime','WordHashCommonBackendCPURoundRuntime','WordHashCommonBackendCPULookupRuntime'],30),
        'query':('R11_native_cpu_query_drafts_2026-11-04',['WordHashCommonBackendCPUFuel','WordHashCommonBackendCPUPreparation','WordHashCommonBackendCPUQuery'],13),
        'mutation':('R11_native_cpu_mutation_drafts_2026-11-04',['WordHashCommonBackendCPUCoreList','WordHashCommonBackendCPUCoreCallback','WordHashCommonBackendCPUCorePipeline','WordHashCommonBackendCPUSequence','WordHashCommonBackendCPUQueryPipeline','WordHashCommonBackendCPUBankMutation'],17),
        'put':('R11_native_cpu_put_drafts_2026-11-04',['WordHashCommonBackendCPUPairGuard','WordHashCommonBackendCPUBranchSequence','WordHashCommonBackendCPUPutCases','WordHashCommonBackendCPUPutCore'],16),
        'payload':('R11_native_cpu_payload_drafts_2026-11-04',['WordHashCommonBackendCPUPayload','WordHashCommonBackendCPUBankPutReturn'],12),
        'bank_front':('R11_native_cpu_bank_front_drafts_2026-11-04',['WordHashCommonBackendCPUIngress','WordHashCommonBackendCPUHashRuntime','WordHashCommonBackendCPUBankFront','WordHashCommonBackendCPUBankPut'],24),
        'unlink_round':('R11_native_cpu_unlink_drafts_2026-11-04',['WordHashCommonBackendCPUUnlinkLeaves','WordHashCommonBackendCPUUnlinkFlowRefinement','WordHashCommonBackendCPUUnlinkAdvance','WordHashCommonBackendCPUUnlinkRound'],20),
        'unlink_diagnostic':('R11_unlink_transfer_diagnostic_2026-11-04',['WordHashCommonBackendCPUUnlinkLeaves','WordHashCommonBackendCPUUnlinkFlowRefinement','WordHashCommonBackendCPUUnlinkAdvanceDiagnostic'],17),
        'unlink_cost_diagnostic':('R11_unlink_cost_diagnostic_2026-11-04',['WordHashCommonBackendCPUUnlinkLeaves','WordHashCommonBackendCPUUnlinkFlowRefinement','WordHashCommonBackendCPUUnlinkAdvanceDiagnostic'],17),
        'depth':('R11_native_cpu_depth_drafts_2026-11-04',['WordHashCommonBackendCPUDepthFields','WordHashCommonBackendCPUDepthProgram','WordHashCommonBackendCPUDepthRuntime','WordHashCommonBackendCPUDepthTest'],30),
        'descent':('R11_native_cpu_descent_drafts_2026-11-04',['WordHashCommonBackendCPUDepthInitialize','WordHashCommonBackendCPUUnlinkDepthFrame','WordHashCommonBackendCPUUnlinkDescentStep','WordHashCommonBackendCPUUnlinkDescent'],20),
        'resume':('R11_native_cpu_resume_drafts_2026-11-04',['WordHashCommonBackendCPUResumeLeaves','WordHashCommonBackendCPUResume'],8),
        'unwind':('R11_native_cpu_unwind_drafts_2026-11-04',['WordHashCommonBackendCPUUnwindDomain','WordHashCommonBackendCPUUnwindStep','WordHashCommonBackendCPUUnwind','WordHashCommonBackendCPUUnlink'],18),
        'bank_unlink':('R11_native_cpu_bank_unlink_drafts_2026-11-04',['WordHashCommonBackendCPUUnlinkEdges','WordHashCommonBackendCPUUnlinkChain','WordHashCommonBackendCPUBankUnlink'],9),
        'erase_front':('R11_native_cpu_erase_front_drafts_2026-11-04',['WordHashCommonBackendCPUFrameLeaves','WordHashCommonBackendCPUFieldBump','WordHashCommonBackendCPUEraseLocation','WordHashCommonBackendCPUEraseFront','WordHashCommonBackendCPUEraseGuards','WordHashCommonBackendCPUEraseLast'],29),
        'owned_front':('R11_native_cpu_owned_front_drafts_2026-11-04',['WordHashCommonBackendCPUQueryFrame','WordHashCommonBackendCPUOwnedFrames','WordHashCommonBackendCPUOwnedEraseFront'],20),
        'input':('R11_native_cpu_input_drafts_2026-11-04',['WordHashCommonBackendCPUInputLowering','WordHashCommonBackendCPUInputProgram','WordHashCommonBackendCPUInputRuntime','WordHashCommonBackendCPUInputRefresh'],15),
        'context_counter':('R11_native_cpu_context_counter_drafts_2026-11-04',['WordHashCommonBackendCPUContextCounterCode','WordHashCommonBackendCPUContextCounters'],9),
        'bank_frame':('R11_native_cpu_bank_frame_drafts_2026-11-04',['WordHashCommonBackendCPUBankFrameLeaves','WordHashCommonBackendCPUUnlinkChainFrame','WordHashCommonBackendCPUBankUnlinkFrame'],8),
        'materialized':('R11_native_cpu_materialized_drafts_2026-11-04',['WordHashCommonBackendCPUBankEntry','WordHashCommonBackendCPUIntrinsicBankUnlink','WordHashCommonBackendCPUOwnedMaterialized','WordHashCommonBackendCPUCounterResultCode','WordHashCommonBackendCPUCounterResult'],22),
        'owned_unlink':('R11_native_cpu_owned_unlink_drafts_2026-11-04',['WordHashCommonBackendCPUOwnedUnlinkPrepared','WordHashCommonBackendCPUOwnedUnlink'],5),
        'protected_unlink':('R11_native_cpu_protected_unlink_drafts_2026-11-04',['WordHashCommonBackendCPURefreshFront','WordHashCommonBackendCPUOwnedRefresh','WordHashCommonBackendCPUOwnedEraseUnlink','WordHashCommonBackendCPUOwnedStack','WordHashCommonBackendCPUOwnedProtectedUnlink'],11),
        'erase_inside':('R11_native_cpu_erase_completion_drafts_2026-11-04',['WordHashCommonBackendCPUFixedFront','WordHashCommonBackendCPUFixedBank','WordHashCommonBackendCPUOwnedFixedBody','WordHashCommonBackendCPUOwnedFixed','WordHashCommonBackendCPUOwnedFirstKey','WordHashCommonBackendCPUOwnedFoundTail','WordHashCommonBackendCPUOwnedFound','WordHashCommonBackendCPUOwnedEraseReady','WordHashCommonBackendCPUOwnedInsideLoaded','WordHashCommonBackendCPUOwnedInsideFrom','WordHashCommonBackendCPUOwnedInside'],32),
        'owned_erase':('R11_native_cpu_owned_erase_drafts_2026-11-04',['WordHashCommonBackendCPUOwnedHashed','WordHashCommonBackendCPUOwnedErase','WordHashCommonBackendCPUOwnedSelectedHash','WordHashCommonBackendCPUOwnedControlErase','WordHashCommonBackendCPUOwnedEraseBoth'],14),
        'frame_finish':('R11_native_cpu_frame_finish_drafts_2026-11-04',['WordHashCommonBackendCPUOwnedCopiesRuntime','WordHashCommonBackendCPUOwnedCapture','WordHashCommonBackendCPUOwnedFramePrepared','WordHashCommonBackendCPUOwnedFrame','WordHashCommonBackendCPUOwnedFrameFinish','WordHashCommonBackendCPUOwnedFinishDual','WordHashCommonBackendCPUOwnedSingleErase'],20),
        'owned_put':('R11_native_cpu_owned_put_drafts_2026-11-04',['WordHashCommonBackendCPUPutMutationFrame','WordHashCommonBackendCPUPutCasesFrame','WordHashCommonBackendCPUPutCoreFrame','WordHashCommonBackendCPUIntrinsicBankPut','WordHashCommonBackendCPUOwnedPayload','WordHashCommonBackendCPUOwnedPutPrepared','WordHashCommonBackendCPUOwnedRawPut','WordHashCommonBackendCPUOwnedPut','WordHashCommonBackendCPUOwnedRawControlPut','WordHashCommonBackendCPUOwnedControlPut','WordHashCommonBackendCPUOwnedDualGuard','WordHashCommonBackendCPUOwnedSinglePut'],38),
        'dual_transfer':('R11_native_cpu_dual_transfer_drafts_2026-11-05',['WordHashCommonBackendCPUConditional','WordHashCommonBackendCPUOwnedArgumentCapture','WordHashCommonBackendCPUOwnedRecordCapture','WordHashCommonBackendCPUOwnedDualSuccess','WordHashCommonBackendCPUOwnedDualAfterPut','WordHashCommonBackendCPUOwnedDual','WordHashCommonBackendCPUOwnedCapturedDual','WordHashCommonBackendCPUOwnedLoadSetup','WordHashCommonBackendCPUOwnedTransferWords','WordHashCommonBackendCPUOwnedTransferLoad','WordHashCommonBackendCPUOwnedTransferAfterLoad','WordHashCommonBackendCPUOwnedTransfer'],28),
        'core_body':('R11_native_cpu_core_body_drafts_2026-11-05',["WordHashCommonBackendCPUOwnedCounterZero","WordHashCommonBackendCPUOwnedBatch","WordHashCommonBackendCPUOwnedCoreSpec","WordHashCommonBackendCPUOwnedNonMigrating","WordHashCommonBackendCPUOwnedCoreTag","WordHashCommonBackendCPUOwnedScheduledPut","WordHashCommonBackendCPUOwnedScheduledErase","WordHashCommonBackendCPUOwnedMigrating","WordHashCommonBackendCPUOwnedCoreBody"],27),
        'core_entry':('R11_native_cpu_core_entry_drafts_2026-11-05',["WordHashCommonBackendCPUInitialInputCode","WordHashCommonBackendCPUInitialCounterCode","WordHashCommonBackendCPUInitialBootCode","WordHashCommonBackendCPUInitialBoot","WordHashCommonBackendCPUInitialCounters","WordHashCommonBackendCPUInitialCaptureCode","WordHashCommonBackendCPUInitialCapture","WordHashCommonBackendCPUInitialSemantics","WordHashCommonBackendCPUInitialNormalize","WordHashCommonBackendCPUInitialEntry","WordHashCommonBackendCPUCoreAfterEntry","WordHashCommonBackendCPUCore"],38)}
    folder_name,modules,expected_new_count=configurations[component]
    if component=='step_dispatch' and n>=893:
        modules.insert(modules.index('WordHashCommonBackendCPUProtectedCore'),'WordHashCommonBackendCPUProtectedRestore')
        expected_new_count=38
    if component=='step_dispatch' and n>=894:
        modules.insert(modules.index('WordHashCommonBackendCPUProtectedFinish'),'WordHashCommonBackendCPUCommitResult')
        expected_new_count=39
    if component=='owned_erase' and n>=856:
        expected_new_count=15
    if component=='core_body' and n>=871:
        expected_new_count=33
    if component=='core_body' and n>=875:
        modules=['WordHashCommonBackendCPUFiniteBatch']+modules
        expected_new_count=39
    if component=='core_body' and n>=878:
        expected_new_count=37
    if component=='core_body' and n>=879:
        modules=['WordHashCommonBackendCPUFlow']+modules
        expected_new_count=40
    if component=='core_body' and n>=880:
        modules.insert(modules.index('WordHashCommonBackendCPUOwnedScheduledPut'),'WordHashCommonBackendCPUOwnedScheduledAfter')
        expected_new_count=41
    folder=H/folder_name
    assert not set(modules).intersection(dependencies)
    source = {}
    with zipfile.ZipFile(archive) as z:
        for module in dependencies:
            data = z.read('source/'+module+'.lean')
            assert sha(data) == hashes[module]
            source[module] = data
    before = H / f'R11_public_component_{n-1}'
    if component=='unlink_round' and before.exists() and read(before/'spec.json')['component'] in ['unlink_diagnostic','unlink_cost_diagnostic']:
        for previous in range(n-2,733,-1):
            earlier=H/f'R11_public_component_{previous}'
            if (earlier/'spec.json').exists() and read(earlier/'spec.json')['component']==component:
                before=earlier
                break
        else:raise AssertionError('Missing original unlink source freeze')
    if before.exists() and read(before / 'spec.json')['component'] == component:
        assert (before / 'results.zip').exists() and read(before / 'observation.json')['unit']['MainPID'] == '0'
        prior = zipfile.ZipFile(before / 'sources.zip')
    elif component == 'hash':
        assert (H / 'R11_module_migration_733_full/results.zip').exists()
        prior = zipfile.ZipFile(H / 'R11_module_migration_733_full/sources.zip')
    else:
        prior = None
    for module in modules:
        data = (folder / (module+'.lean')).read_bytes(); text = data.decode('utf-8')
        if component in ['budget_work','controller_branch','ram_lookup_loop','ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation']:
            from lean_delimiter_preflight import check as check_delimiters
            check_delimiters(text,module)
        assert text.startswith('module\n') and '@[expose] public section' in text and len(text.splitlines()) <= 10000
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|elab|macro|syntax|implemented_by|extern)\b|debug\.', text)
        assert not re.search(r'set_option\s+(maxRecDepth|maxHeartbeats|maxMemory)', text)
        for dep in re.findall(r'^public import ([A-Za-z0-9_.]+)\s*$', text, re.M):
            assert dep in source, (module, dep)
        if prior and 'source/'+module+'.lean' not in prior.namelist():
            added_review=read(folder/('REVIEW_894.json' if component=='step_dispatch' and n>=894 else 'REVIEW_893.json' if component=='step_dispatch' and n>=893 else 'REVIEW_880.json' if component=='core_body' and n>=880 else 'REVIEW_879.json' if component=='core_body' and n>=879 else 'REVIEW_875.json' if component=='core_body' else 'REVIEW.json'))
            assert component in ['lookup_step','lookup_loop','mutation','put','core_body', 'core_entry', 'step_dispatch','ram_lookup_loop','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation'] and added_review['reviewed_module_additions'][module]==n
        elif prior:
            original = prior.read('source/'+module+'.lean').decode('utf-8')
            compared=text
            if component=='costed_start' and n>=921 and module=='WordHashCommonBackendCPUCostedStart':
                from costed_start_layout_921 import normalize as normalize_costed_record
                original=normalize_costed_record(original,compared,read(folder/'REVIEW_921.json'),module)
            if component=='constructed_start' and n>=914 and module in ['WordHashCommonBackendCPUInitialView','WordHashCommonBackendCPUResidentHistory']:
                from constructed_start_layout_914 import normalize as normalize_record_layout
                original=normalize_record_layout(original,compared,read(folder/'REVIEW_914.json'),module)
            if component=='frame_finish' and n>=858 and module=='WordHashCommonBackendCPUOwnedCopiesRuntime':
                from proof_classification_856 import normalize_frame_parentheses
                original=normalize_frame_parentheses(original,compared,read(folder/'REVIEW_858.json'),(folder/'REVIEW.json').read_bytes())
            if component=='owned_erase' and n>=856 and module=='WordHashCommonBackendCPUOwnedControlErase':
                from proof_classification_856 import normalize
                original=normalize(original,compared,read(folder/'REVIEW_856.json'),(folder/'REVIEW.json').read_bytes())
            if component=='unlink_round' and n>=793 and module=='WordHashCommonBackendCPUUnlinkAdvance':
                abbreviation=read(folder/'REVIEW.json')['reviewed_charge_abbreviation']
                assert abbreviation['attempt']==793 and abbreviation['definition']=='charge'
                assert abbreviation['no_state_runtime_or_cost_body_change'] and not abbreviation['limits_changed']
                assert text.count('\nabbrev charge ')+text.count('\ndef charge ')==1
                compared=text.replace('\nabbrev charge ','\ndef charge ',1)
                original=original.replace('\nabbrev charge ','\ndef charge ',1)
            if component=='core_body' and n>=871 and module=='WordHashCommonBackendCPUOwnedBatch':
                if n>=875:
                    from core_batch_extraction_875 import normalize as normalize_batch
                    factor_review=read(folder/('REVIEW_880.json' if n>=880 else 'REVIEW_879.json' if n>=879 else 'REVIEW_878.json' if n>=878 else 'REVIEW_875.json'))
                else:
                    from core_batch_factorization_871 import normalize as normalize_batch
                    factor_review=read(folder/'REVIEW_871.json')
                original=normalize_batch(original,factor_review)
                compared=normalize_batch(compared,factor_review)
            if component=='core_body' and n>=879 and module in read(folder/'REVIEW_879.json')['flow_factorization']:
                from core_flow_factorization_879 import normalize as normalize_flow
                flow_review=read(folder/('REVIEW_880.json' if n>=880 else 'REVIEW_879.json'))
                original=normalize_flow(original,flow_review,module)
                compared=normalize_flow(compared,flow_review,module)
            if component=='core_body' and n>=876 and module=='WordHashCommonBackendCPUFiniteBatch':
                from core_batch_extraction_875 import normalize_unused_binder
                alpha_review=read(folder/'REVIEW_876.json')
                original=normalize_unused_binder(original,alpha_review)
                compared=normalize_unused_binder(compared,alpha_review)
            if component=='ram_preparation':
                for datatype in [r'^inductive .*?(?=^inductive |^structure |^def |^theorem |^attribute |^section|^end |\Z)',r'^abbrev .*?(?=^abbrev |^def |^theorem |^attribute |^section|^end |\Z)']:
                    assert re.findall(datatype,original,re.M|re.S)==re.findall(datatype,compared,re.M|re.S)
            if component=='ram_producer':
                from producer_layout_999 import normalize as normalize_producer_parser
                original=normalize_producer_parser(original,read(folder/'REVIEW.json'),module)
                for datatype in [r'^inductive .*?(?=^inductive |^structure |^def |^theorem |^attribute |^section|^end |\Z)',r'^abbrev .*?(?=^abbrev |^def |^theorem |^attribute |^section|^end |\Z)']:
                    assert re.findall(datatype,original,re.M|re.S)==re.findall(datatype,compared,re.M|re.S)
            if component=='ram_observation':
                from observation_layout_984 import normalize as normalize_observation_grouping
                original=normalize_observation_grouping(original,read(folder/'REVIEW.json'),module)
                for datatype in [r'^inductive .*?(?=^inductive |^structure |^def |^theorem |^attribute |^section|^end |\Z)',r'^abbrev .*?(?=^abbrev |^def |^theorem |^attribute |^section|^end |\Z)']:
                    assert re.findall(datatype,original,re.M|re.S)==re.findall(datatype,compared,re.M|re.S)
            if component=='ram_unlink_controller' and n>=978 and module=='WordHashCommonBackendRAMUnlinkRounds':
                from c02_control_lift_refactoring import normalize as normalize_control_lift
                original=normalize_control_lift(original,compared,read(folder/'REVIEW.json'),module)
            if component in ['budget_work','controller_branch','ram_lookup_loop','ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation']:
                header=r'^theorem .*?(?=\s*:=\s*by\b)'
                assert re.findall(header,original,re.M|re.S)==re.findall(header,compared,re.M|re.S)
            if component=='ram_lookup_loop':
                from lookup_loop_layout_951 import normalize as normalize_loop_fields
                original=normalize_loop_fields(original,read(folder/'REVIEW.json'),module)
                compared=normalize_loop_fields(compared,read(folder/'REVIEW.json'),module)
                data_header=r'^structure .*?(?=^structure |^def |^theorem |^attribute |^section|^end |\Z)'
                assert re.findall(data_header,original,re.M|re.S)==re.findall(data_header,compared,re.M|re.S)
            if component in ['ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation']:
                data_header=r'^structure .*?(?=^structure |^def |^theorem |^attribute |^section|^end |\Z)'
                assert re.findall(data_header,original,re.M|re.S)==re.findall(data_header,compared,re.M|re.S)
            for pattern in [r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)', r'^theorem .*?(?=\s*:=)']:
                before_declarations=re.findall(pattern,original,re.M|re.S);after_declarations=re.findall(pattern,compared,re.M|re.S)
                if component=='unwind' and n>=815 and module=='WordHashCommonBackendCPUUnlink' and pattern.startswith('^def '):
                    output=read(folder/'REVIEW.json')['reviewed_measurement_output']
                    assert output['attempt']==815 and output['runtime_run_unchanged'] and output['all_cost_expressions_and_theorem_headers_unchanged']
                    before_declarations=[d.replace(output['old'],output['new']).replace(output.get('intermediate_new',output['new']),output['new']) if d.startswith('def profile ') else d for d in before_declarations]
                    assert sum(d.count(output['new']) for d in after_declarations if d.startswith('def profile '))==1
                if component=='unlink_round' and n>=794 and pattern.startswith('^theorem '):
                    expansion=read(folder/'REVIEW.json')['reviewed_scalar_statement_expansion']
                    assert expansion['attempt']==794 and expansion['no_new_premise_no_bound_change_no_runtime_change'] and not expansion['limits_changed']
                    if module in expansion['headers']:
                        header=expansion['headers'][module]
                        def expanded(declaration):
                            return declaration.replace(header['old'],header['new']) if declaration.startswith('theorem '+header['theorem']+' ') else declaration
                        before_declarations=[expanded(d) for d in before_declarations]
                        after_declarations=[expanded(d) for d in after_declarations]
                        assert sum(d.count(header['new']) for d in after_declarations if d.startswith('theorem '+header['theorem']+' '))==1
                if component=='lookup_loop' and n==755 and module=='WordHashCommonBackendCPULookupLoop' and pattern.startswith('^def '):
                    factorization=read(folder/'REVIEW.json')['reviewed_definition_factorization']
                    assert factorization['attempt']==n and factorization['definition']=='profile'
                    assert re.findall(r'^def profile .*?(?=\s*:=)',original,re.M|re.S)==re.findall(r'^def profile .*?(?=\s*:=)',text,re.M|re.S)
                    before_declarations=[d for d in before_declarations if not d.startswith('def profile ')]
                    after_declarations=[d for d in after_declarations if not d.startswith('def profile ')]
                assert before_declarations==after_declarations,module
        source[module] = data; hashes[module] = sha(data)
        names[module] = ['DynamicLexBFS.'+module+'.'+name for name in re.findall(r'^theorem ([A-Za-z0-9_]+)', text, re.M)]
    if prior:
        prior.close()
    new_count = sum(len(names[m]) for m in modules)
    assert new_count == expected_new_count
    scope = ('Exact specialized hash, original binary/product/amount/shifted/profile and PhysicalABI reference;targets80/160/114/434/519.' if component == 'hash' else
             'Original supported stack-code tree and both branches, actual data-address safety and instruction reference;targets56 times nodes/448. Callback readiness derived from initial CoreRep, with the original callback on the ACTUAL restored prestate;allowance+55 or allowance+140 including bank writes. No counterfactual raw-memory equality is asserted.')
    if component=='framed':
        scope='Lower the SAME BackendStackLists.compile on arbitrary original supported instruction lists;derive intermediate safety,full stack representation and Cache with bound448 times list length. Preserve address/value through the original callback at the ACTUAL restored prestate. Compile the SAME original BackendFramedCall.program and prove its SAME reference result,including actual79-register save/native callback/158-instruction restore,with execution bound native allowance+106231 and actual bank installation plus execution native allowance+106316. Generic before/callback/after-list composition is instantiated by an explicit program identity;no replacement runtime or counterfactual raw-memory equality.'
    if component=='lookup_step':
        scope='Execute CPUTarget.compile of the SAME BackendLookupStep.program:packetStep callback followed by the original decrementFuel instruction. Derive actual-trajectory bank/CoreRep/Cache continuation and stored reference to PhysicalLoops.stepRaw from initial representations;execution target native allowance+503 or allowance+588 including85 bank writes. Prove the canonical represented fuel drops by1 and strictly decreases when positive;the enclosing loop is still pending. No counterfactual raw-memory identity.'
    if component=='guard':
        scope='Compile the SAME original BackendGuard.program with safety derived from initial bank and Cache;execution bound72. Execute the actual four-operation compiler comparisonPrefix and hardware comparison;derive the original guard Boolean,full bank,CoreRep,stored CoreRep and Cache with bound77. Prove exact fuel-zero and active-test observations for the pending lookup loop. No callback,alternate runtime,desired output/cost/readiness premise or counterfactual raw-memory identity.'
    if component=='lookup_loop':
        scope='Compose original physical guard/comparison programs,the SAME compiled lookup step,tag/next literal writes and continuation test into actual rounds and recursive lookup. Derive round representation and termination from the actual finite-word RAM fuel. No reference execution or arbitrary cutoff. Targets8 for a literal write,13 for tag test,native allowance+665 per advance,allowance+678 per round and(allowance+678) times SAME original BackendLookup.visits for whole lookup;result represents SAME PhysicalLoops.lookup;include85 writes on installation. Host recursion/control has not yet been realized in finite stored controller/code;no counterfactual raw-memory identity.'
        scope+=' Explicit755 recursion factorization preserves the original751 round equation;concrete equation and uniqueness theorems check its behavior. The generic termination premise is instantiated by the ACTUAL proved round_decreases,not an outstanding invariant field.'
    if component=='runtime':
        scope='State-only primitive/ROM interpreters,ROM-directory reader/native invoke/restore/callback/commit,CPU target,guards/tag handling,lookup round and whole lookup;prove FULL-state erasure to the SAME checked profiles. Runtime leaves use primitive/metadata run and state-only recursors,without cost/event writers. Derive all concrete termination obligations from actual finite-word fuel. Transfer full-bank/CoreRep/Cache,SAME PhysicalLoops.lookup result and the existing(allowance+678) visits bound to SAME InteriorLookup.profile work. No reference fallback,arbitrary cutoff or outstanding generic invariant contract. Finite stored outer controller/code/source ownership and query preparation are still pending.'
    if component=='query':
        scope='Lower SAME BackendFuel.start/queryTail/program with derived load/write safety and intermediate Cache;fuel targets240(query)/128(unlink). Compile SAME BackendPreparation.program:ACTUAL querySetup/unlinkSetup callback then original fuel computation;derive bank/CoreRep/Cache continuation,targets native allowance+295/183. State-only preparation and checked state-only lookup compose to SAME PhysicalKernels.query with charge allowance+295+(allowance+678) times SAME InteriorLookup.profile work on prepareQuery output. Preserve original7<2^dataWidth width condition;no desired output,cost or readiness contract and no counterfactual source-memory equality.'
    if component=='mutation':
        scope='SAME original StackLists compiler and actual native callbacks,with state-only runtime/full-bank/CoreRep/Cache continuation and bound448 per list instruction or native allowance+55 per callback. Compose SAME overwrite path:checked query,overwriteInputsCode,overwrite callback,to SAME PhysicalKernels.overwrite. Compose SAME insertion path:restore caller,putInputsCode,insert and flag callbacks,to exact original BankMutation.insert_refines reference. Prove measured operation bounds and stored-core results;derive every intermediate invariant. Outer BankPut guards/branches and enclosing frame/input observation refinement remain pending;no desired result/cost/readiness contract or counterfactual source-memory equality.'
    if component=='put':
        scope='Lower SAME PairGuard.prepare and operands;derive load safety,Cache,full-bank/CoreRep preservation,actual comparison outcomes and117-operation bound. State-only missing/room tests compose original restore/overwrite/finish-true,insert,finish-false branches. Original caller-save/query prefix yields SAME PhysicalKernels.put with full-bank/CoreRep/Cache,stored-core consequence and summed actual selected-branch charge. All intermediate invariants are derived;initial representation and original width premises remain. Required enclosing frame/input/metadata observations remain open.'
    if component=='payload':
        scope='Lower SAME BackendPayload.program with derived safety and31 actual operations(copy8+write23). Carry explicit actual RAM payload word through full-bank representation to extra.address;do not infer its value from CoreRep alone. Compose SAME prepared put core and actual bankReturn caller,then prepend actual payload installation,to exact physical write(argument.live)/put/returned expression. Full bank/CoreRep/Cache and stored-core results,actual selected operation sums. Original BankFront ingress/setup/hash and derivation of input/payload observations from that front remain pending.'
    if component=='bank_front':
        scope='Lower original Ingress instruction/list with actual incoming CPU-bank move4 and original register-write23:27 per instruction,2133 for original79-instruction program. Derive physical/logical input coherence,full bank/CoreRep/Cache,safety/readiness and payload-address preservation. Original argument/setup callbacks and checked hash434 preserve these observations;compose actual payload/install/put/return to SAME complete PhysicalBank.put. Retain initial actual incoming/payload RAM observations,initial representations and original width premise. Initial physical-bank/input construction and enclosing controller/metadata/frame instantiation remain open.'
    if component=='unlink_round':
        scope='Instantiate SAME UnlinkFlow.flow with exact CPU original guards,recordLoad,pair match,unlinkClear,continueProgram and stored tags. Prove same WordHashUnlinkMachine.advance decision,full bank/CoreRep/Cache and outer-frame preservation;state-only erasure and2*allowance+2706 charge. Final actual tag test gives full round2*allowance+2719 and continuing rounds strictly decrease actual stored RAM fuel. All generic premises instantiated by actual procedures. Depth increment/descent,resume/unwind,rootPush/prepareUnlink prefix,pop/head/headWrite suffix and complete PhysicalBank.unlink remain open.'
    if component in ['unlink_diagnostic','unlink_cost_diagnostic']:
        scope='DIAGNOSTIC ONLY. Preserve the exact787 Advance prefix through erasure except for its diagnostic namespace;check identity probes of the failing statement type and separate actual cost/RAM-memory projections. The original candidate and every paper audit root remain unchanged.17 named prefix statements duplicate existing incomplete work and confer ZERO new paper-proof credit. This component must never replace CURRENT_PUBLIC_SOURCE or close a paper gate.'
    if component=='depth':
        scope='Lower the six original BackendDepth.bump(up/down) scalar operations and original DepthTest read/literal/comparison with checked CPU register/metadata primitives. Prove exact original logical effects,full bank/CoreRep/Cache,outer frame and actual RAM typed-depth transport;readiness accepts arbitrary incoming depth words. Actual RAM fuel is unchanged. Exact execution charges29 up,30 down and12 test;state-only erasure. Typed reference results retain explicit actual input RAM typing,for original clears to establish later. Initial clears,descent,resume/unwind,prefix/suffix and full PhysicalBank.unlink remain open.'
    if component=='descent':
        scope='Lower SAME original two-step initialProgram with exact7 and establish actual stored typed zero from arbitrary incoming depth. Compose actual794 UnlinkRound and796 depth increment in original descent order. Derive loop termination from actual RAM fuel,not a desired contract. Refine SAME WordHashUnlinkMachine.descend with typed depth/full bank/CoreRep/Cache/outer frame,source visits including terminal visit and bound(2*allowance+2748)*visits;initialized descent adds7 and actual final RAM depth+1 equals source visits. State-only loop erases separate measurement. Both original clear call sites in full unlink,resume/unwind,prefix/suffix and full PhysicalBank.unlink remain pending.'
    if component=='resume':
        scope='Compose original popCode,pair guard(cursor,saved.next),backCode or restoreCode/unlinkWrite at actual intermediate CPU states,to SAME WordHashUnlinkMachine.resume. Derive full bank/CoreRep/Cache,full outer/depth frame,actual RAM depth equality/typing and selected branch chargeA+6892. State-only erasure;both branches retained;no counterfactual source-memory reset or desired result/cost/readiness premise. Unwind typed-domain construction from checked descent,unwind loop,prefix/suffix,both clear call sites and full PhysicalBank.unlink remain pending.'
    if component=='unwind':
        scope='Compose SAME original initialized descent and depth-test/down/resume unwind into actual CPU procedure refining WordHashPhysicalLoops.unlink. Construct typed phase from checked initialized descent;derive termination from actual RAM depth,not an outstanding structure contract. Full bank/CoreRep/Cache,typed zero and outer frame;actual stepA+6934,unwind(A+6934)*(depth+1),full inner unlink(3*A+9682)*source visits+7. State-only erasure;both resume branches and terminal test retained. Outer original clear,rootPush/preparation prefix,pop/head/headWrite suffix and complete PhysicalBank.unlink remain pending.'
    if component=='bank_unlink':
        scope='Compose SAME ingress/argument/setup/hash,outer clear,rootPush/preparation prefix,inner clear/descent/unwind,pop/head/headWrite suffix and bankReturn into complete actual WordHashPhysicalBank.unlink refinement. Derive intermediate full-bank/CoreRep/Cache,final typed zero and stored-memory CoreRep. PrefixA+1975,suffixA+3191,complete chain2*A+5180+(3*A+9682)*visits,complete bank5*A+7912+(3*A+9682)*visits on original hashed/prefixed source. Both clears and all branches retained;initial actual incoming RAM observation/representation and original width condition retained. Prepared selected CPU operations only;initial physical-bank/input construction and enclosing composition remain pending.'
    if component=='erase_front':
        scope='Lower original arbitrary-field bump,locationProgram,eraseTail,originalCode/query search,savedCode variants,missing/loadMissing guards and lastProfile prepare/bump/operands/comparison in the SAME order. Full bank/CoreRep/Cache,actual guard outcomes,full frame for callbacks/location/load/guards and state-only runtime. Derive safety/readiness from actual initial bank/CoreRep/Cache. Bump29/30,save1792,location112,loadA+167,searchA+743+(A+678)*source query work,missing117,loadMissing117,last173. Query frame,owned/control/input/counter lifting and complete erase case composition remain pending;no desired result,cost,readiness or frame contract is substituted.'
    if component=='owned_front':
        scope='Derive the full limit/counter/depth/incoming/owned frame for actual lookup rounds and their actual RAM-fuel loop, query preparation and originalCode/search. Lift query/search/location/load and all three guards to original physical ControlState.Rep and OwnedRep. All seven instances use checked actual procedures; no desired result/cost/frame contract remains. Existing selected charges unchanged; complete erase, input/bootstrap and counter synchronization remain pending.'
    if component=='input':
        scope='Lower original OwnedInput.load/capture/instruction/profile and both refresh plans into actual CPU moves and checked source programs. Prove complete state erasure to state-only Primitive.run, full bank/original physical control/Cache/OwnedRep, all intermediate safety and next Valid. Derive every incoming RAM slot for both banks from actual 29-slot preparation, at most1392 selected operations. Valid is constructed from previous checked Result; no future output/cost/frame contract. Initial physical bank/bootstrap and complete erase remain pending.'
    if component=='context_counter':
        scope='Lower the same original ContextCounters.run into source context.initialized/move destination-head then source context.live/move destination-live. Both destination banks included. Prove actual state-only execution, full bank, updated original physical-control relation, Cache, OwnedRep and next Valid, at most96 selected operations. No future output/cost/frame contract. Complete erase branches and protected unlink/fixed calls remain pending.'
    if component=='bank_frame':
        scope='Prove preserved ingress/hash/prefix frame and actual weak limit/counter/incoming/owned frame through the same complete initialized unlink chain and PhysicalBank.unlink, including both original depth clears and bankReturn. Instantiate original physical-control and owned-input relations with actual typed zero and unchanged selected operation bound. No new runtime, unchanged-depth requirement, desired output/cost/preservation contract or reference fallback. Actual caller input preparation and CounterResult remain to compose.'
    if component=='materialized':
        scope='Input-independent actual RAM bank entry and complete unlink are proved equal in state and measured charge to the same checked procedures, for any actual incoming witness; no semantic input/reference is selected for runtime. Original materialized plans and unlinkPlan execute all29 input slots and derive actual incoming RAM observation at most1392 operations. Original CounterResult packet true nodeTag/fuel moves refine the updated physical-control counters, preserve owned input and actual RAM depth/typing at most96 operations. Both banks and arbitrary key operands included; no desired output/cost/preservation contract.'
    if component=='owned_unlink':
        scope='Compose actual29-slot unlinkPlan preparation, complete input-independent bank unlink and original return-counter recording into SAME OwnedUnlink.reference. Construct Incoming and next Valid only from executed preparation and checked actual intermediate results. Derive full CPU bank, physical-control, Cache, saved OwnedRep and actual typed zero, both banks/arbitrary key operands. Complete selected bound5A+9400+(3A+9682)*source visits; no desired outcome/cost/representation contract and no runtime semantic input choice. Refresh/protected/fixed/full erase and enclosing controller remain.'
    if component=='protected_unlink':
        scope='Compose actual refreshPlan input/portsLoad/refresh callbacks, owned unlink and original savedCode/resavedCode/pop into SAME OwnedProtectedUnlink.reference. Full bank/control/Cache/OwnedRep/actual typed zero, both saved variants, both banks and arbitrary key operands. Derive every Incoming and next Valid from actual executed preparation/results. Refresh2A+3635, refreshed unlink7A+13035+(3A+9682)*visits, complete protected unlink7A+16619+(3A+9682)*visits. No replacement reference execution or future desired-cost/preservation contract. Fixed/first-key/Found/full erase and enclosing controller remain.'
    if component=='erase_inside':
        scope='Compose same actual fixed plant/close, first-key capture, both Found tails and complete Inside search/guards/load/counter/last/success branches. Plant hashes fuel; close does not hash. Derive full bank/control/Cache and branch-correct saved input, including changed captured input, to original OwnedFixed/OwnedFirstKey/OwnedFound/OwnedInside.reference and outputInput. Fixed bounds6A+7910/7476,capture48; Found/Inside sum actual selected subprocedure charges and source query/unlink visits. Host branch dispatch remains excluded until stored-controller composition; no estimated branch is called a literal CPU operation. Outer hash/erase, EraseBoth and enclosing Core/Step/initialized History remain.'
    if component=='owned_erase':
        scope='Execute distinct original stored-frame and selected-counter hash plans with all29 actual RAM slots/value-hash front and SAME complete Inside. Derive full bank/control/Cache/branch-correct owned input/next Valid to OwnedErase and OwnedControlErase references. Sequential false/true-bank calls use actual intermediate state and updated input, directly refining PhysicalControl.eraseBoth.state. Direct stored-core consequence matches PhysicalErase.erase; actual head/live CPU words match eraseOutcome heads/lives. Hash bound2A+4069 and combined checked selected costs/source visits. Initial representations/width preserved; no semantic reference/input runtime choice or future desired-cost/result contract. Enclosing Core/Step/initialized History, acceptance/metadata/frame finishing, host controller/source construction and full RAM/time gates remain.'
    if component=='frame_finish':
        scope='Execute all29 current-register reads into incoming slots then all29 owned copies, exact original FrameInput plans and actual19-step loadCode/caller for normalize/single/dual. Compose frame/capture and complete dual/capture/normalize/capture. Compose complete actual ControlErase with single frame/capture and original true acceptance. Derive every incoming observation/next Valid from execution and retain full initial bank/control/Cache/OwnedRep. Capture232+1392=1624,frame A+1960,frame/capture A+3584,dual finish2A+7168; single erase sums actual source costs. Exact original references/output inputs and direct stored finishDual/finishErase core/frame consequences. Host Boolean packaging/dispatch excluded from selected primitive counts. Put/acceptance and enclosing Core/Step/initialized History remain.'
    if component=='owned_put':
        scope='Prove actual preserved caller frame across existing pair guards,payload,insert/overwrite/refusal,save/query/put and bank return. Execute input-independent same bankPut with29-slot selected preparation and original payload load/copy, optional actual counter result and refresh wrappers. Derive all incoming/payload RAM observations and next Valid from actual execution. Exact original OwnedRawPut/OwnedPut/OwnedRawControlPut/OwnedControlPut references; complete single insertion includes returned packet true.answerTag guard,single frame/capture,original saved-input/acceptance and direct stored finishPut core/frame. Payload56,preparation1448,unchanged selected bank put source/query-work bound,counter96,refresh2A+3635,guard117,frame/capture A+3584. Original initial representations/width retained; no future desired cost/result/frame contract or semantic-input runtime choice. Dual acceptance and enclosing Core/Step/initialized History remain.'
    if component=='dual_transfer':
        scope='Execute original arbitrary-field argument capture and current-record key/value capture. Compose complete dual raw new-bank insertion/actual returned-packet guard/conditional counter record and old-bank erase to exact PhysicalControl.dual state/acceptance and original outputInput. Captured dual uses actual loaded record. Complete transfer composes refresh,original29-slot zero-key setup without hashing,cursor/recordLoad,actual load-missing guard and conditional captured dual to exact PhysicalControl.transfer state/acceptance/outputInput. Derive every observation/next Valid from actual execution under original bank/control/Cache/OwnedRep/word-width hypotheses. Generic conditional lemma is instantiated with actual checked branches. Capture48,record capture96,setup2A+3635,words2A+110,transfer load6A+7380; complete charges sum actual subprocedure costs/source visits. Scheduled batch,migrating/core dispatch and enclosing Core/Step/initialized History remain.'
    if component=='core_body':
        scope='Execute actual RAM counter-zero test,recursive four-transfer batch,scheduled put/erase,migrating frame finish and actual current-tag core dispatch. Prove full actual CPU bank/control/Cache/OwnedRep propagation,exact PhysicalBatchStages/PhysicalSchedule states and acceptance,and complete physical core body/frame/heap/acceptance with selected executed subprocedure charge. Direct counter-zero lowering reads actual represented counter and preserves RAM with4 primitive operations;its private scratch effects differ from the older guard. All other original references/saved-inputs retained;every intermediate Valid derived. No semantic-input runtime selection or future desired result/cost/readiness premise. Initial normalization/bootstrap,whole Core/Step/initialized History and finite stored outer controller remain.'
    if component=='frame_preparation':
        scope='Execute actual generic field reads and all15 frame fields, current-frame entered/metadata plans, original19-step load/caller, and returned actual frame. Lower original computed-product comparison with full CPU-bank safety and charge. Execute all preparation arithmetic/tests/decision branches, target choice, original3-word input load, reservation code and four actual context reads. Compose optional reservation/entered-frame outcome, accepted/refused/mismatched/no-supply/migrating paths, normalization and protected stack save/restore into complete original PhysicalPreparation.prepare stored-memory and returned Option Frame. All intermediate observations/Valid derived under original initial bank/control/Cache/OwnedRep and word width; no desired next-frame/outcome/cost contract. Selected bounds frame read600,current frame A+1960,current-frame result A+2560,computed guard197,input load576,context160 and original static decision/stack bounds. Birth/metadata/install and actual ready frontend after preparation,complete Step/initialized History,initial graph representation and whole-runtime/allocated-space gates remain.'
    if component=='ready_frontend':
        scope='Execute original birth load/choice and protected restore, metadata input/ingress/caller/frame read and protected install, all absence branches, raw normalization and actual current-frame read, preparation then ready resume, original partial frame capture then ready, producer then complete frontend. Exact original PhysicalLifecycle.front stored-memory and returned next-frame consequence. Every intermediate observation/Valid derived under original bank/control/Cache/OwnedRep and word width; no supplied desired next frame/output/cost contract. Selected original decision/192 arithmetic/448 stack counts,metadata A+2560,partial capture840. Host observations/decoding/packaging/dispatch/source construction,allocation and latency excluded. Complete Step/initialized History,graph initialization,finite stored controller/source ownership,simultaneous RAM,graph expectation/ordinary BFS/manuscripts and fresh whole-source/imported-kernel/CI/artifact/referee/Palomar remain.'
    if component=='complete_step':
        scope='Compose actual complete frontend with actual accepted/rejected dispatch using its computed optional next frame. Derive full stored state,acceptance and saved input to original OwnedNativeStep.reference;charge actual frontend plus selected dispatch. Read returned frame from RAM and prove published-frame equality,adding600 selected operations. Derive PhysicalStep continuation with preserved stack prefix/SP and heap,then actual recursive History validity and equality of returned frame/outside-stack heap to InteriorHistory and PhysicalHistory from original represented valid sound initial state/layout/stack budget. No supplied desired next frame/output/cost contract. Initial graph/CPU bank/Cache/stack/soundness/layout construction,whole-history cost and finite stored controller/source ownership/host costs,allocated RAM,graph expectation/ordinary BFS/manuscripts and fresh whole-source/imported-kernel/CI/artifact/referee/Palomar remain.'
    if component=='initialized_history':
        scope='Execute original initialization plan with actual salt/all29 incoming slots,19-word frame ingress/initialization caller/actual15-field read,original seed arithmetic,protected save/restore,original79-word entry and15-word return/capture. Prove exact PhysicalInitialize.initial stored memory and derive initialized frame/Sound/stack prefix/SP/outside heap. Compose actual initializer output directly into actual CPU History;prove InteriorHistory.start and PhysicalHistory.start agreement without initial Sound or desired output premise. Original initial CPU bank/control/ROM Cache/OwnedRep/physical-stack/layout/width/stack-budget hypotheses remain;constructing them from actual graph is open. Selected counts frame input1392,load/caller A+1960,frame result A+2560,seed192/instruction,stack448/instruction,entry3525,return A+3476. Whole-History cost,stored controller/source ownership and host costs,allocated RAM,graph expectation/ordinary BFS/both manuscripts and fresh whole-source/imported-kernel/CI/artifact/referee/Palomar remain.'
    if component=='constructed_start':
        scope='Construct pointwise input heap/register encoding,zero scratch/PC,original deterministic ROM image/directory writes,control/owned fields and85-slot CPU installation. Derive initial bank/control/ROM Cache/OwnedRep/Ready/Valid. Construct empty physical stack and literal input,then run actual initializer/history. Prove resident-input frame/outside-heap agreement with InteriorHistory.start and PhysicalHistory.start without CPU/ROM Cache/physical-stack representation or initialized Sound premises. Resident heap is initial input data;word width,Layout,limitSize,stack budget remain. This is semantic input representation construction,not a costed finite graph loader or stored outer controller. Graph-to-resident-input map/construction cost,whole-History cost,host costs,allocated RAM,graph expectation/ordinary BFS/manuscripts and fresh source/kernel/CI/artifact/referee/Palomar remain.'
    if component=='costed_start':
        scope='Execute finite primitive metadata repetitions at known input width and prove original-loop full-state equality. Execute actual loader-plan programs for original ROM/directory and literal RAM stores for all85 CPU words. Build source view from actual executed metadata/ROM state;derive bank/control/Cache/owned/Ready/Valid and run actual initialized History. Match both original history starts and selected startup count5*d+30*N+752 with powers/masks actually computed. Metadata primitive source nodes10*d+13 explicitly width dependent. No starting representation/Sound or desired output/cost contract. Graph loading,source/AST construction,host costs,stored outer controller/code ownership,whole-History/graph expected time,allocated RAM,ordinary BFS/manuscripts and final source/kernel/CI/artifact/referee/Palomar remain.'
    if component=='producer':
        scope='Execute all original arithmetic operations, actual RAM source-word decoding, pair guards and recursive decision/list programs. Instantiate complete selector with protected stack save/normalize/choose/restore, all candidate input/body instructions and both validity branches, actual flag/bits/salt/capacity reads, protected candidate save/compute/restore, optional candidate dispatch and complete ProducerStart. Derive every intermediate Valid from actual execution; retain original full CPU bank/control/Cache/OwnedRep and word-width hypotheses. Exact original references, saved input and returned Option Made; direct stored-memory consequence matches PhysicalProducer.start, not a supplied candidate. Selected bounds arithmetic192 per op,word read40,guard117,candidate guard234,compute1962,view237,result2199,stack448 per original instruction plus checked frame/producer prefix charges. Actual preparation/ready frontend after producer, complete Step/initialized History, initial graph representation and whole-update time/space remain.'
    if component=='step_dispatch':
        scope='Execute actual29-word argument/return preparation and original79-step ingress or15-step return ingress, with Incoming and every next Valid derived from execution. Compose actual caller/save/restore/full-input capture and complete producer prefix. Compose actual marshal, complete physical Core, protected register-stack save/restore and return/commit into exact original accepted/rejected dispatch references, saved input,frame,heap and acceptance. Bounds argument1392,marshal/entry3525,raw capture A+1679,prefix A+5204,return1797,commit A+3476,protected core448 per original stack instruction plus measured complete Core and marshal charges. Original initial full bank/control/Cache/OwnedRep and word-width retained; no desired future outcome/cost/preservation contract and no semantic input/reference selected for runtime. The next-frame value is an explicit dispatch input; actual selector/candidate/preparation frontend and whole Step/initialized History remain to compose.'
    if component=='controller_branch':
        scope='C02.2b finite branch subcomponent: reify the actual literal guard comparison into the existing CPUTarget branch language,then instantiate both branches of actual lookup advance. Full raw hardware-state equality and exact selected-charge equality to the unchanged guarded advance;derive its original allowance+665 bound from initial representation. No desired result,Boolean,cost or branch-outcome premise. This removes the two host Boolean selections in lookup advance only. Source/code construction,stored outer loop,all other controller observations,streaming whole-history composition and complete host/control cost remain open;C02.2 is not closed. Graph binding/expectation,allocated RAM,ordinary BFS and all final paper/kernel/CI/artifact/referee/Palomar gates remain.'
    if component=='ram_lookup_loop':
        scope='C02.2b actual lookup loop component: finite CPUTarget body and actual register-word exit comparison,with a fixed conditional exit/back edge. State-only execution and measured execution agree;derive strict decrease from actual stored RAM fuel. Full output equality to unchanged CPULookupRuntime.run and original physical lookup refinement;selected leaf/comparison/back-edge charge at most(allowance+679) times existing visits,then existing interior lookup work. No supplied future outcome,cost,termination premise or representation witness used for computation. This is finite structured control,not a proof of encoded source placement or complete enclosing controller/history. Source/control creation and placement C02.2c,all other loops/observations/decodes,streaming whole-history composition and complete cost remain open;C02.2 is not closed. Graph binding/expectation,allocated RAM,ordinary BFS and final full source/kernel/CI/artifact/referee/Palomar gates remain.'
    if component=='ram_lookup_factored':
        scope='C02.2b finite lookup structured control: same code and state-only run as the unaccepted950-961 candidate. Factor only the counter through a generic finite Code value;profile_original must prove its literal original expression. Preserve all15 old complete interfaces,derive termination from actual RAM fuel,and conjoin full old-runtime equality and original physical lookup refinement with selected leaf/conditional/back-edge charge at most(allowance+679) times original visits/interior work. No desired future result,cost or termination contract. This does not prove encoded source creation/placement,other controller loops/observations,whole streaming history or complete host/control cost;C02.2 remains open. Graph binding/expectation,allocated RAM,ordinary BFS and final full source/kernel/CI/artifact/referee/Palomar gates remain. No limits or Python/manuscript/runtime-performance changes.'
    if component=='ram_preparation':
        scope='C02-B/B2 full finite frame preparation. Execute original stack save, normalization, current-tag test, target arithmetic/all tests including dense computed product, destination/source read, dynamic destination and supplied-capacity transfers, literal limit copy, same test, reservation decisions, all four original context-read CPU effects, both canonical15word frame-return paths, and stack restore on every success/failure branch. The discarded reservation Context is never decoded at runtime. Preserve original full CPU and Option Frame, with core selected charge/bound plus84. Before the core, execute four explicit fixed-register assignments preserving Made presence/bits/salt/capacity across the snapshot;prove exact saved words and derive their representation from actual B1 Agreement. Complete wrapper selected charge/bound plus88. Four new fixed output words,21 total,not an allocated RAM theorem. The supply word premise describes current input registers,not a future result. Present is a static branch/code parameter for producer terminal composition,not a logical-word decode. Raw/base/limit loading,source construction/encoding/placement remain C02-C/C03. B3 ready/install, B4 accepted dispatch,B5 inventory,shared complete call/whole resident history/complete cost,graph instantiation,expectation,simultaneous allocated RAM,ordinary BFS and C10 audits/CI/artifact/referee/submission remain. Preserve every33 full header,runtime definition,Program and Saved/State/Slot field from first submission. No future output/cost/ready hypothesis,no limits/Python/performance change.'

    if component=='ram_producer':
        scope='C02-B/B1 actual producer. Statically compose the accepted full selector with candidate save, dynamic bits operand transfer, original input/body arithmetic, both validity tests, all three Made payload reads and stack restore. Add one explicit ordinary word move from the existing17word output bank to CPU scratch;replace the actual leading literal with this move and retain every following mask/store/write. No new registers,no runtime logical-word decode,no code construction from a decoded selected bits value. Prove full original CPU state,Option Made presence and all3canonical payload words,with actual candidate charge+13 and producer charge/bound+17. Raw/base remain explicit input parameters;their resident loading and per-call source preparation remain C02-C/C03. All state/cost/validity bridges derive from actual checked selector/candidate executions. Complete preparation,ready/install,accepted dispatch and inventory classification remain C02-B/B2-B5;source construction/encoding/placement,streaming input,shared complete call/whole resident history,complete cost,graph binding,expectation,allocated RAM,ordinary BFS and final whole-source/kernel/CI/artifact/referee/submission remain C02-C/D/E and C03-C10. No limits,Python executable or performance changes.'

    if component=='ram_frame_control':
        scope='Partial C02-B payload-preserving finite composition. Compile the actual full selector, including stored save/restore stacks, actual normalize input/ingress/callback and the original decision syntax; preserve the original full CPU state,Option-word presence and canonical payload,with selected cost at most original selector charge/bound plus5. Static terminal substitution preserves payload registers and executes no host Option match;derive its exact selected count including elimination of the old terminal. Compile both actual frame-return paths,including current-frame preparation/ingress/callback and all15 output fields,with original CPU/result equality and actual preparation charge plus676. Compile actual rejection restore/input/copies to existing finite word instructions,with original CPU/flag equality and bound ROMNativeCall.allowance+1680 including terminal. All preparation,readiness and costs derive from actual input state and original concrete programs. Original accepted handler,producer/candidate/ready/metadata/frame preparation controls and full Option(Frame) dispatch remain;this is not full C02-B or C02.2. Source/AST construction and encoding/placement,C02-C streaming input,C02-D shared complete call and whole resident history substitution,C02-E complete accounting,C03-C10 remain. No runtime logical-word decoding;lowerFrame occurs only in specification. No limits,Python executable or performance result changes;final whole-source/imported-kernel acceptance remains C10.'

    if component=='ram_observation':
        scope='C02-B observation/decision/frame-output component. Execute each word source once,then explicit literal/load/mask-literal/bitAnd operations. A finite extension adds15 frame-output registers and2 auxiliary word registers,disjoint from the original CPU bank. Full original CPU state and canonical embedded logical outputs are proved;no runtime typed-word lowering or arbitrary put-cost contract. Initialize the actual15-register frame and unroll its actual15 source/capture blocks;derive676 selected word/control operations. Compile the original decision syntax to finite word branches and these concrete CPU/output instructions;derive original result refinement and old decision bound+5. All helper premises are instantiated from the actual initializer or represented input state. C02-B dispatch and remaining interpreter/host sites remain;C02-C source construction/placement, C02-D shared complete call and resident whole-history substitution,C02-E complete accounting, graph binding,expectation,allocated RAM,ordinary BFS and final source/kernel/CI/artifact/referee/submission remain. The seventeen fixed word registers are explicit;no heap-frame placement, whole-history,whole-C02 or paper promotion. No limits,Python executable or performance changes.'
    if component=='ram_unlink_controller':
        scope='C02-A composed actual unlink controller: finite resume branches and descent/depth/unwind bodies, actual stored-fuel/depth termination, full equality to unchanged CPUUnlink.run and its original physical unlink refinement, with all selected conditional/back edges charged. Derive a universal factor-two comparison to the actual original initialized unlink charge, then its original visit bound. No future outcome,cost,readiness or termination contract. Encoded source/placement,other decisions and host reads/packing,streaming complete resident History,graph binding,expectation,allocated RAM, corrected ordinary BFS and final whole-source/kernel/CI/artifact/referee/submission remain. C02.2 and both papers stay open. No limits,Python executable,manuscript or performance-table change.'
    if component=='ram_unlink_advance':
        scope='C02.2b actual unlink-advance: four actual guard decisions and original load,clear,continue/tag leaves compile to existing finite CPUTarget programs. Full raw-state equality and exact selected-cost equality to unchanged CPUUnlinkAdvance on initial Live states. Generic word-branch and fixed-tree proofs are instantiated with nine proved actual leaf projection equalities;no desired future outcome,cost or validity contract. Descending/depth/unwind loops,resume branch,source construction/placement,remaining observations and streaming whole-history/complete accounting stay open;C02.2 is not closed. No graph expectation,allocated RAM,Python performance,manuscript or final whole-source/kernel/CI/artifact/referee/Palomar promotion.'
    if component=='budget_work':
        scope='C02.3: Derive pointwise CPU-to-existing-native budget domination through actual put,erase,dual/transfer/batch/Core,accepted/rejected dispatch and returned-frame read. Closed Nat scale constants are independent of input width,graph and history. Compose the existing all-physical-state NativeStepPhysicalCharge to deterministic ABI step work,then actual continuation induction through the SAME measured state-only History,actual initializer and constructed resident startup. Conjoin final InteriorHistory.start semantics and selected work bound startup+K*(ABI.start.work+1). No future cost/output,auxiliary-control equality or supplied trace assumption. Universal pointwise domination avoids a separate uniqueness/invariance claim about C02.1 auxiliary Trace witnesses. Selected primitive units only: complete source/controller/host cost remains C02.2;graph loading/concrete call binding/expectation,allocated RAM,ordinary BFS and all paper/source/kernel/CI/artifact/referee/Palomar gates remain. No algorithm runtime/manuscript or limit change;no complete C02/paper promotion.'
    if component=='history_charge':
        scope='C02.1: Instrument the SAME actual recursive complete CPU History,including actual returned-frame reads;prove measurement erasure to its unchanged state-only runtime and derive every per-call budget from actual represented intermediate states. Construct a core-reference Trace whose exact budgets are the proved CompleteCall bounds,with output representation and one budget per edit. Execute the actual initializer and resident startup with all starting representations derived;sum actual selected startup,initializer and call charges,and conjoin final InteriorHistory.start semantics. No desired next state,output,cost or supplied budget trace premise. Trace constrains each reference core/frame but not every auxiliary physical-control field;its sum is not yet bounded by deterministic ABI history work. C02.3 must discharge that bridge. Complete source/controller/host cost,graph instantiation/expectation,allocated RAM,ordinary BFS,both manuscript and fresh source/kernel/CI/artifact/referee/Palomar gates remain. No Python/manuscript change,no gate promotion,no limit change.'
    if component=='core_entry':
        scope='Execute complete actual initial caller boot:save limit,read29 real input words,copy owned inputs and initialize4 migration counters. Normalize frame,refresh only15 saved frame words and heap while preserving saved packet/argument inputs,reinitialize counters from actual normalized current frame,and compose complete Core. Initial assumptions are full CPU bank/CoreRep/Cache and original width;initial ControlRep,OwnedRep,Current and every next Valid are derived from actual execution. Exact original normalized reference/outputInput and complete PhysicalCore.execute core/frame/heap/acceptance. Selected bounds boot1864,partial frame capture840,counter initialization192,normalization suffix A+2992,complete entry A+4856 plus existing measured core-body bound. Initial graph-to-physical bank/Cache construction and same Step/initialized History remain.'
    scope += ' Prepared execution counts exclude source/AST construction, stored enclosing controller/source/code ownership, allocation/lifetimes and total RAM. SAME Core/Step/initialized History physical composition,graph expectation,ordinary BFS/both manuscripts and final whole-source/imported-kernel/CI/public artifact/referee/Palomar remain. All six original deliverables,initial representations and original graph/query/adaptive/raw-world/prefix exclusions are retained;no future desired-cost/output/readiness contract.0 accepted credit;no limit change.'
    if component=='core_entry':
        scope=scope.replace('SAME Core/Step/initialized History physical composition','SAME Step/initialized History physical composition')
    if component=='complete_step':
        scope=scope.replace('SAME Core/Step/initialized History physical composition',
            'Construction of the actual initialized state for the now-checked complete update and conditional physical History')
    if component=='initialized_history':
        scope=scope.replace('SAME Core/Step/initialized History physical composition',
            'Initial graph-to-CPU bank/ROM Cache/physical-stack/layout construction for the now-checked actual initialized History')
    if component=='constructed_start':
        scope=scope.replace('SAME Core/Step/initialized History physical composition',
            'Costed graph-to-resident-input construction and stored controller composition for the now-checked constructed initialized History')
    if component=='costed_start':
        scope=scope.replace('SAME Core/Step/initialized History physical composition',
            'Graph loading,source construction and stored controller composition for the now-counted startup and initialized History')
    spec = dict(component=component, remote_host='157.181.172.111', remote_folder=f'/home/morse/codex-bfs-public-20261104-{n}',
                remote_unit=f'codex-bfs-public-20261104-{n}.service', toolchain='leanprover/lean4:v4.35.0-rc3',
                dependency_order=dependencies, new_modules=modules, source_sha256=hashes, theorem_names=names,
                statement_count=sum(map(len,names.values())), new_statements=new_count, scope=scope,candidate_folder=folder.relative_to(ROOT).as_posix(),
                cache_folder=cache_folder, cache_report_name=cache_report_name, cache_report_sha256=sha(cache_report.read_bytes()),
                cache_driver_name=cache_driver, cache_driver_sha256=cache_driver_hash, cache_object_sha256=cached['object_sha256'],
                parent_validation=parent_validation, parent_validation_sha256=sha((ROOT / parent_validation).read_bytes()),
                inner_kernel_timeout_seconds=1800, full_imported_kernel_invoked=False, new_accepted_proof_credit=0, whole_paper_verified=False)
    if component in ['unlink_diagnostic','unlink_cost_diagnostic']:
        spec.update(diagnostic_only=True,new_paper_proof_credit=0,promotable=False)
    if component in ['framed','lookup_step','guard','lookup_loop','runtime','query','mutation','put','payload','bank_front','unlink_round','depth','descent','resume','unwind','bank_unlink','erase_front','owned_front','input','context_counter','bank_frame','materialized','owned_unlink','protected_unlink','erase_inside','owned_erase','frame_finish','owned_put','dual_transfer', 'core_body', 'core_entry', 'step_dispatch', 'producer', 'frame_preparation', 'ready_frontend', 'complete_step', 'initialized_history', 'constructed_start', 'costed_start','history_charge','budget_work','controller_branch','ram_lookup_loop','ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation']:
        review_path=folder/('REVIEW_921.json' if component=='costed_start' and n>=921 else
                           'REVIEW_914.json' if component=='constructed_start' and n>=914 else
                           'REVIEW_894.json' if component=='step_dispatch' and n>=894 else
                           'REVIEW_893.json' if component=='step_dispatch' and n>=893 else
                           'REVIEW_880.json' if component=='core_body' and n>=880 else
                           'REVIEW_879.json' if component=='core_body' and n>=879 else
                           'REVIEW_878.json' if component=='core_body' and n>=878 else
                           'REVIEW_876.json' if component=='core_body' and n>=876 else
                           'REVIEW_875.json' if component=='core_body' and n>=875 else
                           'REVIEW_871.json' if component=='core_body' and n>=871 else
                           'REVIEW_858.json' if component=='frame_finish' and n>=858 else
                           'REVIEW_856.json' if component=='owned_erase' and n>=856 else 'REVIEW.json');review=read(review_path)
        assert review['new_modules']==modules and review['new_statements']==new_count
        assert not review['limits_changed'] and not review['whole_paper_verified'] and review['new_accepted_proof_credit']==0
        spec.update(component_review=review_path.relative_to(ROOT).as_posix(),component_review_sha256=sha(review_path.read_bytes()))
    out.mkdir(exist_ok=False)
    with zipfile.ZipFile(out / 'sources.zip','w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('manifest.json',json.dumps(spec,indent=2)+'\n')
        for module,data in source.items(): z.writestr('source/'+module+'.lean',data)
    spec['input_archive_sha256']=sha((out/'sources.zip').read_bytes())
    shutil.copyfile(H/'run_r11_public_component.py',out/'driver.py')
    spec['driver_sha256']=sha((out/'driver.py').read_bytes())
    write(out/'spec.json',spec); (out/'SCOPE.md').write_text(scope+'\n')
    print(json.dumps(dict(prepared=n,dependencies=len(dependencies),fresh_modules=modules,statements=spec['statement_count'],new_statements=new_count)))
    sys.exit(0)

spec = read(out/'spec.json')
assert sha((out/'sources.zip').read_bytes())==spec['input_archive_sha256']
assert sha((out/'driver.py').read_bytes())==spec['driver_sha256']
folder,unit = spec['remote_folder'],spec['remote_unit']
assert folder==f'/home/morse/codex-bfs-public-20261104-{n}' and unit==f'codex-bfs-public-20261104-{n}.service'
if mode == 'launch':
    assert not (out/'launch.json').exists()
    lo,hi=active_card['attempt_range']
    assert lo<=n<=hi and active_card['attempts_launched']==list(range(lo,n))
    assert active_card['status'] in ['ready','in_progress'] and len(active_card['deliverables'])==6
    preflight='''from pathlib import Path
import json,subprocess
p=Path(FOLDER);assert p.parent==Path.home() and not p.exists()
s=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(x.split()[0].startswith('codex-') for x in s.splitlines() if x.split())
available=int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))*1024
assert available>=12000000000
p.mkdir(mode=0o700);print(json.dumps(dict(allocated=True)))
'''.replace('FOLDER',repr(folder))
    remote(preflight)
    for path,name in [(out/'sources.zip','sources.zip'),(out/'spec.json','transport.json'),(out/'driver.py','run_r11_public_component.py')]:
        run_external(['scp',*opts,str(path),'157.181.172.111:'+folder+'/'+name],check=True)
    code='''import subprocess,json
folder=FOLDER;unit=UNIT
s=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(x.split()[0].startswith('codex-') for x in s.splitlines() if x.split())
cmd=['systemd-run','--user','--unit='+unit]
for p in ['MemoryMax=8000000000','MemorySwapMax=0','TasksMax=512','MemoryAccounting=yes','KillMode=control-group','OOMPolicy=kill','RuntimeMaxSec=3600','WorkingDirectory='+folder,'StandardOutput=append:'+folder+'/service.log','StandardError=append:'+folder+'/service.log']:cmd.append('--property='+p)
subprocess.run(cmd+['/usr/bin/python3',folder+'/run_r11_public_component.py'],check=True)
print(json.dumps(dict(launched=True)))
'''.replace('FOLDER',repr(folder)).replace('UNIT',repr(unit))
    remote(code);write(out/'launch.json',dict(host=spec['remote_host'],folder=folder,unit=unit,driver_sha256=spec['driver_sha256'],memory_max_bytes=8000000000,swap_max_bytes=0))
    hp=H/'PLANNING_HANDOFF.json';h=read(hp);cp=ROOT/h['active_proof_card'];c=read(cp);lo,hi=c['attempt_range']
    assert lo<=n<=hi and c['attempts_launched']==list(range(lo,n))
    c.update(status='in_progress',attempts_launched=list(range(lo,n+1)),remaining_attempt_identifiers=list(range(n+1,hi+1)));write(cp,c)
    h['next_proof_card'].update(attempts_launched=c['attempts_launched'],remaining_attempt_identifiers=c['remaining_attempt_identifiers'])
    h.update(remote_job_terminal_and_progress_fetched=False,no_remote_research_job_expected_at_handoff=False)
    h['public_component_audit']=dict(attempt=n,active=True,unit=unit,folder=folder,source_statements=spec['statement_count'])
    write(hp,h);print(json.dumps(dict(launched=n,unit=unit)));sys.exit(0)

code='''from pathlib import Path
import json,subprocess
p=Path(FOLDER)
state=dict(x.split('=',1) for x in subprocess.check_output(['systemctl','--user','show',UNIT,'--property=MainPID','--property=ActiveState','--property=MemoryMax','--property=MemorySwapMax','--property=MemoryCurrent','--property=MemoryPeak'],text=True).splitlines() if '=' in x)
def optional(n):return json.loads((p/n).read_text()) if (p/n).exists() else None
print(json.dumps(dict(unit=state,progress=optional('progress.json'),failure=optional('failure.json'),result=optional('component_pass.json'))))
'''.replace('FOLDER',repr(folder)).replace('UNIT',repr(unit))
observed=remote(code);write(out/'observation.json',observed)
if mode == 'observe':
    p=observed['progress'] or {}
    failure=observed['failure'] or {}
    brief={module:dict(exit_code=value['exit_code'],diagnostics=[line for line in value['log'].splitlines() if re.search(r': (?:error(?:\([^)]*\))?|warning):',line)])
           for module,value in failure.get('failures',{}).items()}
    print(json.dumps(dict(active=observed['unit']['MainPID']!='0',stage=p.get('stage'),compiled=p.get('compiled_modules'),reused_count=len(p.get('reused_modules',[])),failure=brief or None,passed=bool(observed['result']))));sys.exit(0)
assert observed['unit']['MainPID']=='0' and observed['progress']['stage'] in ['complete','failed']
assert not (out/'results.zip').exists()
pack='''from pathlib import Path
import json,hashlib,zipfile
p=Path(FOLDER)
with zipfile.ZipFile(p/'results.zip','w',zipfile.ZIP_DEFLATED) as z:
 for f in p.iterdir():
  if f.is_file() and (f.suffix in ['.json','.log'] or f.name=='run_r11_public_component.py'):z.write(f,f.name)
 for f in (p/'source').glob('*.lean'):z.write(f,'source/'+f.name)
print(json.dumps(dict(sha256=hashlib.sha256((p/'results.zip').read_bytes()).hexdigest())))
'''.replace('FOLDER',repr(folder))
packed=remote(pack)
run_external(['scp',*opts,'157.181.172.111:'+folder+'/results.zip',str(out/'results.zip.part')],check=True)
assert sha((out/'results.zip.part').read_bytes())==packed['sha256']
(out/'results.zip.part').replace(out/'results.zip');write(out/'retrieval.json',packed)
print(json.dumps(dict(retrieved=n,results_sha256=packed['sha256'],stage=observed['progress']['stage'])))
