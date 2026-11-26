"""Record/recover the active WHOLE space round, without partial acceptance."""
from pathlib import Path
from copy import deepcopy
import hashlib,io,json,os,subprocess,sys,zipfile
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from evidence_storage import activate_history
from whole_space_prepare import check_target,evidence_bytes
from round_hygiene import declarations,privacy
from math_round import verify_accepted_record
sha=lambda d:hashlib.sha256(d).hexdigest()
def read(p):return json.loads(evidence_bytes(p))
def write(p,v):p.write_bytes((json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode())
def git(*a):return subprocess.check_output(['git',*a],cwd=ROOT)
def physical():return sorted(Path(base)/n for base,_,names in os.walk(ROOT/'bfs',followlinks=False) for n in names)
ATTEMPT=int(sys.argv[2]) if len(sys.argv)>2 else 6
assert ATTEMPT in [6,9,12,17,18,24,31,32,36,43,46,48,49,52,55,61,66,71,74,78,80,83,84], 'Select an explicitly checked supporting delivery.'
OUT=HERE/f'evidence/wholespace_{ATTEMPT:02d}'
def diagnostic():
    check_target();m=read(OUT/'sources.json');d=read(OUT/'diagnostic.json')
    assert d['status']=='compile_only_no_acceptance' and d['modules']==m['dependency_order']
    assert d['source_sha256']=={n:e['sha256'] for n,e in m['sources'].items()}
    expected_modules,expected_theorems={6:(709,56),9:(710,64),12:(713,77),17:(723,127),
      18:(726,139),24:(733,152),31:(738,168),32:(738,168),36:(742,187),
      43:(752,218),46:(759,240),48:(765,253),49:(768,261),52:(771,277),55:(773,285),
      61:(780,301),66:(786,318),71:(793,335),74:(798,341),78:(805,348),80:(811,365),
      83:(814,368),84:(814,368)}[ATTEMPT]
    assert len(m['sources'])==expected_modules and sum(len(v) for n,v in m['theorem_names'].items() if n.startswith('PaperWholeSpace'))==expected_theorems
    for item in m['sources'].values():assert sha((HERE/item['path']).read_bytes())==item['sha256']
    assert d['resource_properties']['MemorySwapMax']=='0' and 0<int(d['resource_properties']['MemoryMax'])<=8000000000
    assert not d['full_type_axiom_kernel_audit_performed']
    return m,d
def persist_support(progress,remaining,links):
    ledger_path=ROOT/'bfs/COMPLETION_LEDGER.json'
    boundary_path=ROOT/'bfs/PAPER_TASK_BOUNDARY.json'
    ledger=read(ledger_path)
    boundary=read(boundary_path)
    counts,closures,claims=(deepcopy(ledger[k]) for k in ('counts','major_obligation_closures','paper_claims'))
    entry=next(p for p in boundary['dynamic_packets'] if p['id']=='D4')
    entry['whole_call_space_work']=progress
    entry['remaining_proof'][1]=remaining
    entry['active_task_contract']['specific_missing_proof']=remaining+(
      ' Obtain fresh source, exact type, allowed-axiom and imported-kernel verification of the complete frozen root.')
    write(boundary_path,boundary)
    ledger['completion_boundary']['sha256']=sha(boundary_path.read_bytes())
    ledger['whole_call_space_work']=progress
    ledger['current_mathematical_progress']['whole_call_space_work']=progress
    active=next(p for p in ledger['active_mathematical_packets'] if p['id']=='D4')
    for key in ['remaining_proof','whole_call_space_work','active_task_contract']:active[key]=deepcopy(entry[key])
    assert (ledger['counts'],ledger['major_obligation_closures'],ledger['paper_claims'])==(counts,closures,claims)
    write(ledger_path,ledger)
    write(HERE/'WHOLE_SPACE_PROGRESS.json',progress)
    (HERE/'WHOLE_SPACE_PROGRESS.md').write_text('# Whole-call space proof\n\n'+progress['summary']+'\n\n'+links+'\n',
      encoding='utf8',newline='\n')
def main():
    require_memory_budget(history=False);mode=sys.argv[1];manifest,passed=diagnostic()
    if mode=='record-active-search':
        assert ATTEMPT in [83,84] and manifest['roots']==[
          'PaperWholeSpaceInitialSearchMean','PaperWholeSpaceGraphInventoryEdits',
          'PaperWholeSpaceActiveSearch','PaperWholeSpaceBankPeak']
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
        block=78 if ATTEMPT==83 else 84
        review=HERE/f'WHOLE_SPACE_STRATEGY_REVIEW_{block}.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        summary=(f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} compiles 814 source-bound modules and 368 supporting theorems. '
          'Active correction derives exact returned registers, amended history, the canonical certificate inventory, '
          'and expected work from the actual cut, discovery, surgery and assigned reseed. Collection and surgery '
          'preserve lookups outside certificate fields and only remove done keys. The actual stored suffix starts '
          'from those returned banks and registers. Its stopping test yields a valid terminal history and '
          'exact reachable coverage. The proved correction and search cost bounds apply to this same execution.')
        progress.update(summary=summary,modules=814,compiled_supporting_theorems=368,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=block+7,
          strategy_review_path=review.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(review.read_bytes()))
        progress['active_boundary_support'].update(
          correction='DynamicLexBFS.PaperWholeSpaceBoundaryProgram.correct_returns',
          search_entry='DynamicLexBFS.PaperWholeSpaceBoundaryProgram.corrected_entry',
          active_search='DynamicLexBFS.PaperWholeSpaceBoundaryProgram.active_search',
          full_correction_returns_proved=True,correction_to_resume_proved=True)
        persist_support(progress,
          'Carry the actual active-search returns through position and cache maintenance and establish the next-call '
          'scratch absence. Carry the checked initializer, registration, and inert phases into the same induction. '
          'Compose resident ownership, live scratch and dictionary migration peaks for each actual phase on the '
          'initialized SpaceTree using the existing ADT space laws.',
          'The [active search task](WHOLE_SPACE_ACTIVE_SEARCH_TASK.json) records the paper claim dependencies, '
          'the checked interfaces, and the remaining work by round.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=814,compiled_supporting_theorems=368,
          new_supporting_theorems=20,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-active-boundary':
        assert ATTEMPT==78 and manifest['roots']==[
          'PaperWholeSpaceInitialSearchMean','PaperWholeSpaceGraphInventoryEdits','PaperWholeSpaceBoundaryPrepare',
          'PaperWholeSpaceBoundarySeed','PaperWholeSpaceBoundaryResume','PaperWholeSpaceBankPeak']
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
        review=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_78.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        summary=(f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} checks 805 source-bound modules and 348 supporting theorems. '
          'The active preparation executes reconstruction, releases detached outer-cell fields in the actual drain, '
          'and runs collection on its returned banks. It returns the exact cut rows and slot counter, with canonical '
          'member fields and the empty outer partition still owned. Reconstruction restores all certificate lookups '
          'after the paid resets under its scratch-key invariant. The actual reseed of assembled rows establishes '
          'the carried certificate inventory and has at most 11 requests per member and 5 per row, with a simultaneous '
          'dictionary and resize bound. The resumption theorem uses the actual correction returns and connects '
          'the continuation correctness, terminal reachable coverage, returned inventory and expected cost. '
          'The full correction-return representation and cost premises still need to be derived from the joined '
          'discovery, surgery and reseed phases.')
        progress.update(summary=summary,modules=805,compiled_supporting_theorems=348,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=79,review_required_before_submission=85,
          strategy_review_path=review.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(review.read_bytes()),
          active_boundary_support=dict(acceptance='compile_only_supporting_dependency',
            program='DynamicLexBFS.PaperWholeSpaceBoundaryProgram.prepare',
            reconstruction_frame='DynamicLexBFS.PaperWholeSpaceFringeReset.reconstruct_frame',
            drain_members='DynamicLexBFS.PaperWholeSpaceOuterDrain.drain_members',
            preparation='DynamicLexBFS.PaperWholeSpaceBoundaryProgram.prepare_inventory',
            reseeding='DynamicLexBFS.PaperWholeSpaceBoundaryProgram.reseed_inventory',
            resumption='DynamicLexBFS.PaperWholeSpaceBoundaryProgram.resume_from_returns',
            full_correction_returns_proved=False,whole_call_proof_complete=False))
        persist_support(progress,
          'Derive the correction-return invariant and expected cost from the checked release-aware preparation, '
          'actual discovery and surgery, and named reseed. Carry legal fields, sparse ownership, done support and '
          'scratch absence through the performed phases. Use the actual corrected returns to instantiate resumption. '
          'Account for post-search maintenance and simultaneous caller scratch throughout the initialized SpaceTree.',
          'The [active boundary task](WHOLE_SPACE_BOUNDARY_PROGRAM_TASK.json) names the checked phase results. '
          'The [source-bound review through 78](WHOLE_SPACE_STRATEGY_REVIEW_78.json) fixes the next attempt block '
          'and the unchanged initialized-space exit.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=805,compiled_supporting_theorems=348,
          new_supporting_theorems=7,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-initial-search':
        assert ATTEMPT==74 and manifest['roots']==[
          'PaperWholeSpaceInitialSearchMean','PaperWholeSpaceGraphInventoryEdits',
          'PaperWholeSpaceGroupingPeak','PaperWholeSpaceCutDrain','PaperWholeSpaceBankPeak']
        from whole_space_prepare import validate
        validate(ATTEMPT)
        review=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_72.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        summary=(f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} checks 798 source-bound modules and 341 supporting theorems. '
          'The initializer certificate search executes the checked seed, actual front reply, release-aware root advance '
          'and complete stored continuation on the returned banks, cursors and node and slot counters. It emits a valid '
          'rooted terminal order with exact reachability and the checked returned certificate inventory. The retained-seed '
          'word-RAM proof gives expected O(n+m) search work. The installed seed uses at most 128(n+1) requests and the '
          'whole search uses at most 4096(n+m+1) requests. With graph row-key support, the same execution uses at most '
          '606504(n+m+1) words across the four dictionaries and their migrations during this search.')
        progress.update(summary=summary,modules=798,compiled_supporting_theorems=341,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=79,
          strategy_review_path=review.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(review.read_bytes()),
          initial_search_support=dict(acceptance='compile_only_supporting_dependency',
            procedure='DynamicLexBFS.PaperWholeSpaceInitialSearch.program',
            initial_inventory='DynamicLexBFS.PaperWholeSpaceInitialSearch.seed_inventory',
            seed_requests='DynamicLexBFS.PaperWholeSpaceInitialSearch.seed_calls',
            search_correct_and_requests='DynamicLexBFS.PaperWholeSpaceInitialSearch.search_correct',
            search_cost_and_peak='DynamicLexBFS.PaperWholeSpaceInitialSearch.search_expected',
            whole_setup_complete=False,whole_call_proof_complete=False))
        persist_support(progress,
          'Feed the verified certificate search result into the rest of setup. Use the checked stored continuation '
          'after active correction and reseeding. Carry all live key families, including position and memo resets, '
          'through registration and update. Account for caller scratch and compose the simultaneous space bound on '
          'the same initialized SpaceTree.',
          'The [initialized search task](WHOLE_SPACE_INITIAL_SEARCH_TASK.json) identifies its paper claims and '
          'coverage. The [source-bound review through 72](WHOLE_SPACE_STRATEGY_REVIEW_72.json) defines the remaining '
          'attempt budget and the initialized-space exit.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=798,compiled_supporting_theorems=341,
          new_supporting_theorems=6,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-inventory':
        assert ATTEMPT==71 and manifest['roots']==[
          'PaperWholeSpaceStoredFinishMean','PaperWholeSpaceFinishInventory','PaperWholeSpaceGraphInventoryEdits',
          'PaperWholeSpaceGroupingPeak','PaperWholeSpaceCutDrain','PaperWholeSpaceInitialMembers','PaperWholeSpaceBankPeak']
        from whole_space_prepare import validate
        validate(ATTEMPT)
        review=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_66.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        summary=(f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} checks 793 source-bound modules and 335 supporting theorems. '
          'The installed seed establishes canonical member fields. The installed pop and sweep preserve them, '
          'and the stored continuation carries this inventory to the returned state, including the failed '
          'stopping test. The counted certificate, outer-link, member-link and owner fields occupy at most '
          '12 per allocated certificate node plus 3 per registered vertex and 2 fixed entries. '
          'The graph dictionary has at most one index entry per live arc and two metadata entries per '
          'registered row under the row-key support invariant. The actual row edit preserves this support '
          'at registered endpoints, including erasures and duplicate edits.')
        progress.update(summary=summary,modules=793,compiled_supporting_theorems=335,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=73,
          strategy_review_path=review.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(review.read_bytes()),
          inventory_support=dict(acceptance='compile_only_supporting_dependency',
            initial_members='DynamicLexBFS.PaperWholeSpaceInitialFields.create_members',
            installed_pop='DynamicLexBFS.PaperWholeSpacePopMember.installed_canonical',
            sweep='DynamicLexBFS.PaperWholeSpaceSweep.refine_inventory',
            stored_advance='DynamicLexBFS.PaperWholeSpaceStoredStep.advance_inventory',
            stored_finish='DynamicLexBFS.PaperWholeSpaceStoredFinish.finish_inventory',
            graph_banks='DynamicLexBFS.PaperWholeSpaceGraphInventory.graph_bank_bounds',
            graph_edit_support='DynamicLexBFS.PaperWholeSpaceGraphInventory.edit_only',
            whole_call_proof_complete=False))
        persist_support(progress,
          'Use the stored continuation in the corrected initializer and active correction/resume. '
          'Carry all live key families through registration and reseeding, including position and memo resets. '
          'Account for caller scratch and use the checked certificate lifetime bounds to normalize the actual '
          'resident and transient occupancy on the same initialized SpaceTree.',
          'The [inventory task](WHOLE_SPACE_INVENTORY_TASK.json) names the exact claim dependencies. '
          'The [source-bound review through 66](WHOLE_SPACE_STRATEGY_REVIEW_66.json) defines the current attempt budget and the initialized-space exit.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=793,compiled_supporting_theorems=335,
          new_supporting_theorems=17,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-stored-finish':
        assert ATTEMPT==66 and manifest['roots']==[
          'PaperWholeSpaceStoredFinishMean','PaperWholeSpaceGroupingPeak','PaperWholeSpaceSweepInventory',
          'PaperWholeSpaceCutDrain','PaperWholeSpaceInitialFields','PaperWholeSpaceBankPeak']
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
        review=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_66.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        summary=(f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} checks 786 source-bound modules and 318 supporting theorems. '
          'The complete release-aware stored continuation uses the actual front, incoming reach and advance replies '
          'to return a valid suffix, terminal certificate, exact reachable coverage and four represented banks. '
          'The remaining-set fuel and row-mass proof charges every distinct successful candidate and the final failed test. '
          'At envelope W, the bank calls are at most 1152W and the original retained-seed expected-cost constant still holds. '
          'At every simultaneous dictionary and resize point of this continuation, storage is at most 148(K+1152W+1), '
          'where K is the maximum actual incoming bank length and the graph model yields W≤n+2m+1. '
          'The returned done bank has at most one entry per registered vertex. '
          'The grouping client changes only touched head keys and restores every incoming lookup from the no-heads invariant. '
          'Its actual dictionary and resize peak is at most 128(K+L+1) with K incoming entries and L labels.')
        progress.update(summary=summary,modules=786,compiled_supporting_theorems=318,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=73,
          strategy_review_path=review.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(review.read_bytes()),
          stored_finish_support=dict(acceptance='compile_only_supporting_dependency',
            source_terminal='DynamicLexBFS.PaperWholeSpaceStoredFinish.source_correct',
            actual_banks='DynamicLexBFS.PaperWholeSpaceStoredFinish.finish_correct',
            expected_and_dictionary_peak='DynamicLexBFS.PaperWholeSpaceStoredFinish.finish_expected',
            graph_envelope='DynamicLexBFS.PaperWholeSpaceStoredFinish.graph_envelope',
            grouping_restores='DynamicLexBFS.PaperWholeSpaceGroupingTrace.group_restores',
            grouping_dictionary_peak='DynamicLexBFS.PaperWholeSpaceGroupingTrace.group_dictionary_peak',
            whole_call_proof_complete=False))
        persist_support(progress,
          'Use the checked stored finish in initialization and correction/resume; carry the live bank inventory '
          'through pop, grouping and maintenance so the next update starts with a graph-size bound. Derive '
          'position and graph-row support, then combine the actual bank peaks with the caller scratch and '
          'certificate lifetime bounds through the unchanged initialized SpaceTree.',
          'The [stored-finish task](WHOLE_SPACE_STORED_FINISH_TASK.json) records the exact source-to-claim correspondence. '
          'The [source-bound review through 66](WHOLE_SPACE_STRATEGY_REVIEW_66.json) records the exact build outcomes '
          'and the remaining initialized-space obligations.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=786,compiled_supporting_theorems=318,
          new_supporting_theorems=17,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-stored-step':
        assert ATTEMPT==61 and manifest['roots']==[
          'PaperWholeSpaceStoredAdvance','PaperWholeSpaceStoredLogical','PaperWholeSpaceDoneInventory',
          'PaperWholeSpaceSweepInventory','PaperWholeSpaceCutDrain','PaperWholeSpaceInitialFields','PaperWholeSpaceBankPeak']
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
        review=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_60.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        summary=(f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} checks 780 source-bound modules and 301 supporting theorems. '
          'The installed pop, actual done-index write, indexed outgoing-row read and release-aware sweep compose on the '
          'same returned banks and counters. The stored advance returns the source-equivalent certificate history with '
          'the original live order, nodes, member state, map, counters, visited state and done handles. The original '
          'logical search model transfers to the released successor. The actual deterministic word/request and retained-seed '
          'expected cost bounds are degree-linear. The done writer and full advance preserve the legal key row, whose '
          'entire resident count is bounded by the registered vertices when the completed-leaf model holds.')
        progress.update(summary=summary,modules=780,compiled_supporting_theorems=301,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=67,
          strategy_review_path=review.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(review.read_bytes()),
          stored_step_support=dict(acceptance='compile_only_supporting_dependency',
            composed_advance='DynamicLexBFS.PaperWholeSpaceStoredStep.advance_correct',
            logical_successor='DynamicLexBFS.PaperWholeSpaceStoredStep.advanced_model',
            expected='DynamicLexBFS.PaperWholeSpaceStoredStep.advance_expected',
            done_bank='DynamicLexBFS.PaperWholeSpaceDoneInventory.bank_bound',
            done_key_preservation='DynamicLexBFS.PaperWholeSpaceDoneInventory.stored_advance_only',
            whole_call_proof_complete=False))
        persist_support(progress,
          'Use the checked advance and transferred logical model in the actual repeated stored finish. '
          'Prove position, graph-row and grouping reset occupancies and carry the member footprint through pop and grouping. '
          'Compose dictionary peaks with caller scratch and show the unchanged initialized SpaceTree for all entries.',
          'The [stored-step task](WHOLE_SPACE_STORED_STEP_TASK.json) records the source-to-claim correspondence. '
          'The [source-bound review through 60](WHOLE_SPACE_STRATEGY_REVIEW_60.json) records the exact build outcomes '
          'and the next search and initialized-space obligations.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=780,compiled_supporting_theorems=301,
          new_supporting_theorems=16,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-sweep-inventory':
        assert ATTEMPT==55 and manifest['roots']==[
          'PaperWholeSpaceSweepRefine','PaperWholeSpaceSweepCorrespondence','PaperWholeSpaceSweepInventory',
          'PaperWholeSpaceInstalledPop','PaperWholeSpaceInitialFields','PaperWholeSpaceCutDrain','PaperWholeSpaceBankPeak']
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
        review=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_54.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        progress.update(
          summary=f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} checks 773 source-bound modules and 285 supporting theorems. '
            'The installed split carries the canonical member invariant through the actual transfer, empty-cell read, '
            'outer splice, certificate fork and cell-map update. The reply-driven sweep derives the registered hits from '
            'the live source cells and preserves the original vertex multiset. At every completed split prefix, '
            'the node fields, live outer row, member links and owner keys together use at most 12N+3V+2 entries, '
            'where N is the allocated certificate-node count there and V the registered vertex count. '
            'The next split uses the same returned records, cursor and counters.',
          modules=773,compiled_supporting_theorems=285,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=61,
          strategy_review_path=review.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(review.read_bytes()),
          sweep_inventory_support=dict(acceptance='compile_only_supporting_dependency',
            installed_split='DynamicLexBFS.PaperWholeSpaceSplitMember.installed_canonical',
            exact_loop='DynamicLexBFS.PaperWholeSpaceSweep.loop_canonical',
            combined_prefix='DynamicLexBFS.PaperWholeSpaceSweep.prefix_inventory',
            whole_call_proof_complete=False))
        persist_support(progress,
          'Carry the invariant through the installed pop/advance and actual stored-search continuation. Account for '
          'the done/position, grouping reset and remaining occupied keys and combine the prefix counts with the in-flight '
          'dictionary and scratch bounds. Compose the initialization, entry, preparation, search and maintenance bounds '
          'through the unchanged initialized SpaceTree.',
          'The [inventory task](WHOLE_SPACE_REQUEST_STATES_TASK.json) gives the precise claim and scope. '
          'The [source-bound review through 54](WHOLE_SPACE_STRATEGY_REVIEW_54.json) records the terminal diagnostics, '
          'the next search/space proof steps and the final acceptance gate.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=773,compiled_supporting_theorems=285,
          new_supporting_theorems=8,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-request-peak':
        assert ATTEMPT in [49,52]
        roots=['PaperWholeSpaceSweepRefine','PaperWholeSpaceSweepCorrespondence','PaperWholeSpaceSweepPrefix',
          'PaperWholeSpaceInstalledPop','PaperWholeSpaceInitialFields','PaperWholeSpaceCutDrain','PaperWholeSpaceBankPeak']
        if ATTEMPT>=50:
            roots.append('PaperWholeSpaceMemberBatch')
        assert manifest['roots']==roots
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        total=sum(len(v) for k,v in manifest['theorem_names'].items() if k.startswith('PaperWholeSpace'))
        summary=(f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} checks {len(manifest["sources"])} source-bound modules '
          f'and {total} supporting theorems. The existing dictionary and resize law now bounds the actual '
          'reply-driven client by 128 times one plus the largest occupied entry count across its request boundaries. '
          'The simultaneous four-bank observation is bounded by 148 times one plus the largest occupied entry count '
          'in any bank across those boundaries. These constants charge neither retained entries nor resize space '
          'by the total number of requests. The existing finite word-margin hypothesis still applies.')
        remaining=('Prove member, position and other key-family support at the actual operation boundaries, including grouping resets. '
          'Compose the checked cut, pop and neighbor pass in stored advance and repeated search, then instantiate '
          'the simultaneous peak theorem throughout the initialized entry and update history.')
        support=dict(acceptance='compile_only_supporting_dependency',
          client_peak='DynamicLexBFS.PaperWholeSpaceRequestStates.client_peak',
          bank_peak='DynamicLexBFS.PaperWholeSpaceRequestStates.bank_peak',
          actual_prefix_predicate='DynamicLexBFS.PaperWholeSpaceRequestStates.Across',
          whole_call_proof_complete=False)
        if 'PaperWholeSpaceMemberBatch' in roots:
            summary+=(' The actual member insertion, movement, erase and prepend clients, and the complete transfer/seed '
              'loop, preserve canonical pointer records over the registered vertices at each request. With the semantic '
              'partition and registered universe, the stored member/owner inventory is at most three entries per registered '
              'vertex plus two per live cell. Vacant sentinels vanish because the real writes omit default self-links.')
            remaining=('Carry the checked member and owner footprint through the complete installed pop, split, initialization '
              'and stored search. Derive the positions, grouping reset and remaining key inventories, instantiate the '
              'simultaneous peak theorem and compose the unchanged initialized SpaceTree.')
            support.update(member_inventory='DynamicLexBFS.PaperWholeSpaceMemberInventory.records_bound',
              member_batch='DynamicLexBFS.PaperWholeSpaceMemberInventory.batch_canonical')
        progress.update(summary=summary,modules=len(manifest['sources']),compiled_supporting_theorems=total,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=55,
          request_peak_support=support)
        persist_support(progress,remaining,
          'The [request-state task](WHOLE_SPACE_REQUEST_STATES_TASK.json) gives the exact source-to-claim connection. '
          'The [source-bound review through 48](WHOLE_SPACE_STRATEGY_REVIEW_48.json) records the next work and final acceptance gate.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=len(manifest['sources']),compiled_supporting_theorems=total,
          new_supporting_theorems=total-253,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-sweep':
        assert ATTEMPT==48 and manifest['roots']==[
          'PaperWholeSpaceSweepRefine','PaperWholeSpaceSweepCorrespondence','PaperWholeSpaceSweepPrefix',
          'PaperWholeSpaceInstalledPop','PaperWholeSpaceInitialFields','PaperWholeSpaceCutDrain']
        from whole_space_prepare import validate
        validate(49)
        strategy=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_48.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        progress.update(
          summary='Guarded Lean 4.35.0-rc3 attempt 48 checks 765 source-bound modules and 253 supporting theorems. '
            'The release-aware neighbor pass uses the actual owner reads, stable grouping and reply-driven split loop. '
            'It derives live source and fresh slot conditions from the remaining groups, retains the original semantic history '
            'and preserves outer support and absence of unused certificate fields. Its original word, request and expected '
            'dictionary-cost envelopes still hold. The member state, node heap, cell map and counters match the recorded source sweep. '
            'At every completed split, the exact returned records and cursor feed the rest, and the field-plus-outer entry '
            'count is at most ten times the number of allocated certificate nodes plus two. Stored-search integration, '
            'the other live record families, and simultaneous request/resize occupancy still precede the full initialized SpaceTree.',
          modules=765,compiled_supporting_theorems=253,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=48,next_submission=49,review_required_before_submission=55,
          strategy_review_path=strategy.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(strategy.read_bytes()),
          sweep_support=dict(acceptance='compile_only_supporting_dependency',
            refine='DynamicLexBFS.PaperWholeSpaceSweep.refine_correct',
            expected='DynamicLexBFS.PaperWholeSpaceSweep.refine_expected',
            same_fields='DynamicLexBFS.PaperWholeSpaceSweep.refine_fields',
            actual_prefix='DynamicLexBFS.PaperWholeSpaceSweep.prefix_continuation',
            core_prefix_inventory='DynamicLexBFS.PaperWholeSpaceSweep.prefix_core_bound',
            whole_call_proof_complete=False))
        persist_support(progress,
          'Prove member, position and other key-family support at the actual operation boundaries, including grouping resets. '
          'Compose the checked cut, pop and neighbor pass in stored advance and the repeated search, then derive simultaneous '
          'request/resize and scratch occupancy throughout the initialized history and prove the unchanged SpaceTree.',
          'The [sweep task](WHOLE_SPACE_SWEEP_TASK.json) gives the exact source-to-claim connection. '
          'The [source-bound review through 48](WHOLE_SPACE_STRATEGY_REVIEW_48.json) records the next work and final acceptance gate.')
        print(json.dumps(dict(attempt=48,modules=765,compiled_supporting_theorems=253,
          new_supporting_theorems=13,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-installed':
        assert ATTEMPT==46 and manifest['roots']==[
          'PaperWholeSpaceInstalledSplit','PaperWholeSpaceInstalledPop','PaperWholeSpaceInitialFields',
          'PaperWholeSpaceCoreInventory','PaperWholeSpaceCutDrain']
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        progress.update(
          summary=f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} checks 759 source-bound modules and 240 supporting theorems. '
            'The installed pop and split return the source node heap, cell map and counters, carry outer-row support '
            'through the full read/partition/node/map composition, and charge two extra requests only on detach. '
            'The canonical initial certificate bank derives absence of unused tagged fields from the actual root/header and seed preparation. '
            'The installed operations preserve that absence. Together, the full tag-7 region and the actual live outer row '
            'occupy at most ten times the number of allocated certificate nodes plus two entries in the same bank. '
            'The cut drain derives its budget from the actual live partition, suffix and recorded fringe and has a checked '
            'linear expected dictionary cost with an empty owned output partition. The full initialized SpaceTree remains open.',
          modules=759,compiled_supporting_theorems=240,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=49,
          installed_key_support=dict(acceptance='compile_only_supporting_dependency',
            pop='DynamicLexBFS.PaperWholeSpaceInstalled.pop_correct',
            split='DynamicLexBFS.PaperWholeSpaceInstalled.split_correct',
            initial_seed='DynamicLexBFS.PaperWholeSpaceInitialFields.seed_certificate_support',
            tagged='DynamicLexBFS.PaperWholeSpaceFieldSupport.entire_tagged_bound',
            actual_core_count='DynamicLexBFS.PaperWholeSpaceCoreInventory.core_records_bound',
            cut_drain='DynamicLexBFS.PaperWholeSpaceCutDrain.cut_drain_correct_mean',
            whole_call_proof_complete=False))
        persist_support(progress,
          'Thread the installed clients through the repeated search, cut/reseed and initialized update history. '
          'Derive the actual member, position and index inventories and combine them with the checked core occupancy and '
          'simultaneous scratch and dictionary laws at the observed phases. Prove the frozen SpaceTree including its temporal bounds.',
          'The [installed client and key task](WHOLE_SPACE_INSTALLED_KEYS_TASK.json) identifies the manuscript dependencies. '
          'The [source-bound review](WHOLE_SPACE_STRATEGY_REVIEW_42.json) records the remaining acceptance gate.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=759,compiled_supporting_theorems=240,
          new_supporting_theorems=22,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-callers':
        assert ATTEMPT==43 and manifest['roots']==[
          'PaperWholeSpaceOuterSeed','PaperWholeSpaceOuterDrainProof','PaperWholeSpaceTaggedInventory']
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
        total=sum(len(names) for name,names in manifest['theorem_names'].items() if name.startswith('PaperWholeSpace'))
        strategy=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_42.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        progress.update(
          summary=f'Guarded Lean 4.35.0-rc3 attempt {ATTEMPT} checks 752 source-bound modules and {total} supporting theorems. '
            'The actual partition-level pop and split retain the source answer or member state, preserve non-outer keys '
            'and add release requests exactly when the existing guard detaches a cell. Seeding preserves support from an '
            'empty outer row. The reply-driven drain releases all non-sentinel outer keys given the existing member budget, '
            'preserves the certificate keys, and pays at most 34 dictionary requests per budget element. The actual entries in '
            'the eight defined tag-7 fields number at most eight per certificate handle. Excluding keys outside the defined fields '
            'and proving the complete initialized SpaceTree remain open.',
          modules=752,compiled_supporting_theorems=total,
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,
          strategy_review_path=strategy.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(strategy.read_bytes()),
          review_required_before_submission=49,
          outer_caller_support=dict(acceptance='compile_only_supporting_dependency',
            pop='DynamicLexBFS.PaperWholeSpaceOuterCallers.pop_front_valid',
            split='DynamicLexBFS.PaperWholeSpaceOuterCallers.split_correct',
            seed='DynamicLexBFS.PaperWholeSpaceOuterCallers.seed_owns',
            drain='DynamicLexBFS.PaperWholeSpaceOuterDrain.drained_outer_key_count',
            tagged_inventory='DynamicLexBFS.PaperWholeSpaceTaggedInventory.actual_tagged_keys',
            installed_machine_composition_complete=False,whole_call_ownership_lifetime_complete=False))
        persist_support(progress,
          'Carry support through the certificate-machine wrappers and initialized output states. Derive the remaining '
          'member, position and index inventories and connect them to actual logical records, including both graph-relative '
          'boundary states and simultaneous scratch and dictionary occupancy. Prove the frozen initialized SpaceTree on that execution.',
          'The [outer caller task](WHOLE_SPACE_OUTER_CALLERS_TASK.json) names the manuscript dependencies. '
          f'The [source-bound schedule]({strategy.name}) retains the original acceptance gate.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=752,compiled_supporting_theorems=total,
          new_supporting_theorems=total-187,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-release':
        assert ATTEMPT==36 and manifest['roots']==['PaperWholeSpaceOuterSpliceProof']
        from whole_space_prepare import validate
        validate(37)
        strategy=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_36.json'
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        progress.update(
          summary='The guarded Lean 4.35.0-rc3 build checks 742 source-bound modules and 187 supporting theorems. '
            'The original outer unlink can retain the detached front slot’s next key; certificate node erasure preserves that key family. '
            'The two-request release clears the detached slot, preserves the live path, and leaves reinsertion at that slot well defined. '
            'Both conditional splice branches preserve the occupied-key invariant. The actual outer-row record count after insertion '
            'and after the splice is at most two keys per live slot including its sentinel. The detach branch makes 11 requests '
            'and the other branch makes 5. Caller composition and the simultaneous certificate-space theorem remain open.',
          source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          modules=742,compiled_supporting_theorems=187,submissions_consumed=36,next_submission=37,
          strategy_review_path=strategy.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(strategy.read_bytes()),
          review_required_before_submission=43,
          detach_ownership=dict(acceptance='compile_only_supporting_dependency',
            stale_front='DynamicLexBFS.PaperWholeSpaceListRelease.stale_front',
            certificate_clear_frame='DynamicLexBFS.PaperWholeSpaceListRelease.certificate_clear_keeps_outer',
            retirement='DynamicLexBFS.PaperWholeSpaceListRelease.retire_correct',
            conditional_splice='DynamicLexBFS.PaperWholeSpaceOuterSplice.correct',
            actual_outer_count='DynamicLexBFS.PaperWholeSpaceOuterSplice.splice_outer_space',
            whole_call_ownership_lifetime_complete=False))
        persist_support(progress,
          'First carry the outer-list support from the canonical empty row through actual pop, split and clear/reset calls. '
          'Derive the simultaneous record inventory and combine it with the already checked node heaps, scratch and dictionary '
          'overlap laws at phase boundaries. Join initialization and every guarded step into the frozen SpaceTree.',
          'The [release proof task](WHOLE_SPACE_RELEASE_TASK.json) identifies the manuscript dependencies. '
          'The [source-bound review](WHOLE_SPACE_STRATEGY_REVIEW_36.json) assigns three pairs of attempts '
          'to the caller proof, simultaneous inventory and final composition in that order.')
        print(json.dumps(dict(attempt=36,modules=742,compiled_supporting_theorems=187,
          new_supporting_theorems=19,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-cache':
        assert ATTEMPT in [31,32] and manifest['roots']==['PaperWholeSpaceEntryHeapBound']
        total=sum(len(names) for name,names in manifest['theorem_names'].items() if name.startswith('PaperWholeSpace'))
        from whole_space_prepare import validate
        validate(ATTEMPT)
        strategy=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_30.json'
        summary=(
          f'Whole-space attempt {ATTEMPT} compiles 738 source-bound modules and {total} supporting theorems. '
          'Both actual cache walks have derived activation bounds, and the normalization leaf collapse '
          'has fixed scratch and no additional live node addresses. The cache observer returns exactly '
          'the installed machine and tip. The combined active core and cache scratch envelope is '
          '526336*(edited graphSize+1) for the covered observations. Every observed node heap on '
          'each guarded API call in the same finite schedule is bounded by 4*edited graphSize+10, '
          'including isolated registration, inert edits, active edits and the returned heap. '
          'The graph size is measured on the registered universe after that call. '
          'Dictionary occupancy, record ownership and phase scratch release in the mathematical model '
          'still have to be composed with this heap component. The complete SpaceTree and final acceptance remain open.')
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        progress.update(summary=summary,source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),
          source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),
          diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),modules=738,compiled_supporting_theorems=total,
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,
          review_required_before_submission=37,strategy_review_path=strategy.relative_to(ROOT).as_posix(),
          strategy_review_sha256=sha(strategy.read_bytes()),
          cache_and_heap_schedule=dict(acceptance='compile_only_supporting_dependency',
            cache_result='DynamicLexBFS.PaperWholeSpaceCacheCall.installed',
            cache_bound='DynamicLexBFS.PaperWholeSpaceCacheCall.active_bound',
            combined_scratch='DynamicLexBFS.PaperWholeSpaceCacheCall.scratch_with_core',
            heap_history='DynamicLexBFS.PaperWholeSpaceEntryHeapBound.heap_tree',
            whole_call_ownership_lifetime_complete=False))
        persist_support(progress,
          'Reuse the checked initialization, actual guarded heap schedule, and combined active core and cache allocations. '
          'Prove the occupied-key inventory, account for simultaneous owned fixed-word records and required scratch, '
          'and justify release across procedure returns in the same initialized SpaceTree under the existing ADT laws.',
          'The [cache and guarded heap task](WHOLE_SPACE_CACHE_TASK.json) lists these dependencies of the '
          '[initialized exit](CERTIFICATE_SPACE_FINAL_EXIT.md). The [review through 30](WHOLE_SPACE_STRATEGY_REVIEW_30.json) '
          'sets the plan for submissions 31–36. The submission counter and claim closure counts are preserved.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=738,compiled_supporting_theorems=total,
          new_supporting_theorems=total-152,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode=='record-entry':
        assert ATTEMPT==24 and manifest['roots']==['PaperWholeSpaceRegistrationPeak']
        from whole_space_prepare import validate
        validate(25)
        strategy=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_24.json'
        summary=(
          f'Whole-space attempt {ATTEMPT} compiles 733 source-bound modules and 152 supporting theorems. '
          'The actual source certificate initializer reserves at most 16384*(graphSize+1) private scratch words, '
          'using the executed root step, seeding, length walk and continuation. '
          'Every actual registration heap point, including intermediate fork writes, lies below the final heap. '
          'For endpoints in an arc edit the normalized heap bound is 2*edited graphSize+5 on the enlarged universe. '
          'The reply-driven four-bank space law includes the other resident banks while the selected bank may copy or resize. '
          'The actual registration client inherits 148*(old per-bank key ceiling + 128*registrations + 1) from its proved request count. '
          'These are compile-checked dependencies of the unchanged whole-call space exit. '
          'The old bank occupancy must still be instantiated wherever used. '
          'Whole-call ownership and scratch release, cache and other in-scope auxiliary phases, initialized SpaceTree and final acceptance remain open.')
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        progress.update(summary=summary,source_manifest=(OUT/'sources.json').relative_to(ROOT).as_posix(),
          source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),diagnostic=(OUT/'diagnostic.json').relative_to(ROOT).as_posix(),
          diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),modules=733,compiled_supporting_theorems=152,
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=31,
          strategy_review_path=strategy.relative_to(ROOT).as_posix(),strategy_review_sha256=sha(strategy.read_bytes()),
          entry_space=dict(acceptance='compile_only_supporting_dependency',
            initializer='DynamicLexBFS.PaperWholeSpaceInitialBound.initial_bound',
            registration_nodes='DynamicLexBFS.PaperWholeSpaceRegistrationPeak.endpoints_bound',
            bank_client='DynamicLexBFS.PaperWholeSpaceBankBound.bound',
            registration_banks='DynamicLexBFS.PaperWholeSpaceRegistration.bank_space',
            whole_call_ownership_lifetime_complete=False))
        persist_support(progress,
          'Compose the checked initializer, registration heap and core allocation estimates with the existing record layouts. '
          'Derive actual dictionary key occupancy at the relevant callers, include cache, inert and any other certificate scratch, '
          'and prove mathematical ownership and release through the same initialized SpaceTree. '
          'Use the existing justified ADT laws.',
          'The [entry task](WHOLE_SPACE_ENTRY_TASK.json) identifies these results as dependencies of the '
          '[initialized exit](CERTIFICATE_SPACE_FINAL_EXIT.md). The [review through 24](WHOLE_SPACE_STRATEGY_REVIEW_24.json) '
          'sets the plan for submissions 25–30. The submission counter and all claim closure counts are preserved.')
        print(json.dumps(dict(attempt=ATTEMPT,modules=733,compiled_supporting_theorems=152,
          new_supporting_theorems=13,new_claim_or_major_closures=0,full_RAM_space_open=True)))
        return
    if mode in ['record-17','record-18']:
        assert mode==f'record-{ATTEMPT}' and ATTEMPT in [17,18]
        from whole_space_prepare import validate
        validate(18)
        summary=('Whole-space round 17 compiles 723 source-bound modules and 127 supporting theorems, adding 50 allocation/caller/graph-comparison lemmas to round 12. Executed boundary list/search/surgery/splice/seed allocation observations are at most 256*(actual rebuild charge+1); resumed grouping/transfer/reachability/continuation allocation is at most 128*(actual finish charge+1). Old invariants and the actual edited graph derive boundary words <=65536*(old graphSize+1), continuation allocation <=32768*(edited graphSize+1), and the combined preparation/correction/continuation observation <=524288*(edited graphSize+1). The one-arc old/new graph comparison is proved. No desired visit/allocation/cost/space budget or future invariant is supplied. These are compile-checked allocation/observation dependencies, not a full RAM realization: persistent ownership, arena lifetime/no-escape composition, dictionary request/repair/migration overlap, remaining initializer/registration/inert/cache/order/tree phases and initialized SpaceTree plus fresh exact-type/axiom/imported-kernel acceptance remain open. No new component, claim or major closure.')
        if ATTEMPT==18:
            validate(19)
            summary=('Whole-space round 18 compiles 726 source-bound modules and 139 supporting theorems, adding 12 dictionary space results to round 17. Actual lookup/erase frames, copied chains, original/post-request/returned-table overlap and split/merge scratch are bounded by 128*(old occupied keys+1) per complete operation, for every seed. The real post-request state uses the OLD cursor; Rows mass is proved without the false assumption that its capacity already equals the changed key count. The SAME reply-driven client derives every next model, reply and finite-word margin and bounds dictionary-internal observations by 128*(initial keys+actual calls+1). Caller storage is separate. The prior actual core allocation envelope <=524288*(edited graphSize+1) is preserved. Algorithm-level caller occupancy/composition, persistent ownership and scratch release/no-escape, remaining entry phases and initialized SpaceTree remain open, followed by complete exact-type/axiom/imported-kernel acceptance. This is compile-only supporting evidence, with no new component, claim or major closure. No Python/backend/ABI/host-allocation gate is added.')
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        progress.update(summary=summary,source_manifest=f'bfs/formal/paper/evidence/wholespace_{ATTEMPT:02d}/sources.json',
          source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),diagnostic=f'bfs/formal/paper/evidence/wholespace_{ATTEMPT:02d}/diagnostic.json',
          diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),modules=len(manifest['sources']),
          compiled_supporting_theorems=139 if ATTEMPT==18 else 127,
          core_allocation=dict(theorem='DynamicLexBFS.PaperWholeSpaceGraphBounds.edited_envelope',
            statement='Actual preparation scratch point + boundary held/arena allocation observation + actual continuation allocation <=524288*(edited graphSize+1).',
            source_allocation_bounds=['BoundarySeed.rebuild: 256*(executed charge+1)','LeafCompletion.finish: 128*(executed charge+1)'],
            actual_old_and_edited_caller_domains_derived=True,one_arc_graph_size_comparison_proved=True,
            full_RAM_ownership_or_arena_execution_composed=False,acceptance='compile_only_supporting_dependency'),
          submissions_consumed=ATTEMPT,next_submission=ATTEMPT+1,review_required_before_submission=25 if ATTEMPT==18 else 19)
        if ATTEMPT==18:
            progress.update(strategy_review_path='bfs/formal/paper/WHOLE_SPACE_STRATEGY_REVIEW_18.json',
              strategy_review_sha256=sha((HERE/'WHOLE_SPACE_STRATEGY_REVIEW_18.json').read_bytes()),
              dictionary_space=dict(operation_theorem='DynamicLexBFS.PaperWholeSpaceDictionaryBounds.step_bound',
                client_theorem='DynamicLexBFS.PaperWholeSpaceDictionaryProgram.correct_space',
                operation_bound='128*(old occupied keys+1)',client_bound='128*(initial keys+actual meaning.calls+1)',
                all_seeds=True,post_request_cap_eq_assumed=False,caller_storage_included=False,
                algorithm_caller_instantiation_complete=False,acceptance='compile_only_supporting_dependency'))
        ledgerPath=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(ledgerPath)
        counts=deepcopy(ledger['counts']);closures=deepcopy(ledger['major_obligation_closures']);claims=deepcopy(ledger['paper_claims'])
        assert counts['completed_major_mathematical_obligations']==4 and len(read(HERE/'claim_closures.json')['claims'])==12
        boundaryPath=ROOT/'bfs/PAPER_TASK_BOUNDARY.json';boundary=read(boundaryPath)
        d4=next(p for p in boundary['dynamic_packets'] if p['id']=='D4');d4['whole_call_space_work']=progress
        d4['remaining_proof'][1]='Reuse compiled preparation, boundary/reseeding and resumed-search allocation/observation bounds on the actual caller, normalized to edited graph size. Compose persistent ADT ownership and private arena lifecycle/no-escape; dictionary occupied-key/request/repair/migration overlap; remaining initializer/registration/inert/cache/order/tree phases. Prove the SAME initialized-history SpaceTree. Allocation observations alone are not a full RAM-space theorem.'
        if ATTEMPT==18:
            d4['remaining_proof'][1]='Reuse the compiled actual core allocation envelope and complete dictionary request/repair/client space laws. Derive actual caller occupied-key/request counts and compose dictionary storage with persistent certificate records and overlapping caller scratch. Compose mathematical ADT ownership and scratch release/no-escape, remaining initializer/registration/inert/cache/order/tree phases, then the SAME initialized-history SpaceTree. Existing primitive laws and actual footprint/lifetime facts suffice; no second per-field implementation is a gate.'
        d4['active_task_contract']['specific_missing_proof']=d4['remaining_proof'][1]+' Obtain the complete frozen-root source/type/axiom/imported-kernel acceptance; no second field-store implementation is a gate.'
        write(boundaryPath,boundary)
        ledger['whole_call_space_work']=progress;ledger['current_mathematical_progress']['whole_call_space_work']=progress
        ledger['completion_boundary']['sha256']=sha(boundaryPath.read_bytes())
        entry=next(p for p in ledger['active_mathematical_packets'] if p['id']=='D4')
        for key in ['remaining_proof','whole_call_space_work','active_task_contract']:entry[key]=deepcopy(d4[key])
        assert ledger['counts']==counts and ledger['major_obligation_closures']==closures and ledger['paper_claims']==claims
        write(ledgerPath,ledger);write(HERE/'WHOLE_SPACE_PROGRESS.json',progress)
        review=('The [review through 18](WHOLE_SPACE_STRATEGY_REVIEW_18.json) permits submissions 19-24; review before 25.' if ATTEMPT==18 else
          'The [review through 12](WHOLE_SPACE_STRATEGY_REVIEW_12.json) permits one remaining submission, 18; review before 19.')
        (HERE/'WHOLE_SPACE_PROGRESS.md').write_text('# Whole-call space proof: active\n\n'+summary+'\n\n'+
          'Contracts: [boundary](WHOLE_SPACE_BOUNDARY_TASK.json), [resume](WHOLE_SPACE_RESUME_TASK.json), [dictionary](WHOLE_SPACE_DICTIONARY_TASK.json). '+review+
          ' Counters are not reset. The [complete initialized exit](CERTIFICATE_SPACE_FINAL_EXIT.md) and mathematical task boundary are unchanged. Whole-paper verification remains open.\n',encoding='utf8',newline='\n')
        print(json.dumps(dict(modules=progress['modules'],compiled_supporting_theorems=progress['compiled_supporting_theorems'],new_supporting_theorems=12 if ATTEMPT==18 else 50,new_claim_or_major_closures=0,full_RAM_space_open=True)));return
    if mode=='record-current':
        assert ATTEMPT==12
        from whole_space_prepare import validate
        validate(13)
        summary=('Whole-space round 12 compiles 713 source-bound modules and 77 supporting theorems, adding 13 actual preparation/caller footprint results to round 09. Actual clear/drain/collect continuations and overlapping retained/output rows are bounded from the executed deterministic collection charge; recorded replay derives that charge. The actual maintained-order caller computes its own cutoff and suffix/residue input and has preparation scratch at most 65536*(old graphSize+1), with no future invariant, visit, allocation or total-space premise. Named-seeding continuation frames are bounded for the remaining correction phase. This is supporting compile evidence only: persistent ADT ownership, dictionary caller/request/repair overlap, remaining correction/resume/initializer/registration/inert/cache/order/tree lifetimes and the initialized whole-call SpaceTree still require composition and fresh exact-type/axiom/imported-kernel acceptance. No new component, claim or major closure.')
        progress=read(HERE/'WHOLE_SPACE_PROGRESS.json')
        progress.update(summary=summary,source_manifest=f'bfs/formal/paper/evidence/wholespace_{ATTEMPT:02d}/sources.json',
          source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),diagnostic=f'bfs/formal/paper/evidence/wholespace_{ATTEMPT:02d}/diagnostic.json',
          diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),modules=713,compiled_supporting_theorems=77,
          strategy_review_sha256=sha((HERE/'WHOLE_SPACE_STRATEGY_REVIEW_12.json').read_bytes()),
          strategy_review_path='bfs/formal/paper/WHOLE_SPACE_STRATEGY_REVIEW_12.json',
          preparation_scratch=dict(theorem='DynamicLexBFS.PaperWholeSpacePrepareCore.bound',
            statement='Every modeled scratch point of the actual stored-order preparation is <=65536*(old graphSize+1).',
            includes=['actual nested clear frames','drain and collection continuations','simultaneous retained and returned fringe rows'],
            excludes=['persistent certificate words','dictionary caller/request/repair overlap','later correction/resume and other entry phases'],
            acceptance='compile_only_supporting_dependency'))
        ledgerPath=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(ledgerPath)
        counts=deepcopy(ledger['counts']);closures=deepcopy(ledger['major_obligation_closures']);claims=deepcopy(ledger['paper_claims'])
        assert counts['completed_major_mathematical_obligations']==4 and len(read(HERE/'claim_closures.json')['claims'])==12
        boundaryPath=ROOT/'bfs/PAPER_TASK_BOUNDARY.json';boundary=read(boundaryPath)
        d4=next(p for p in boundary['dynamic_packets'] if p['id']=='D4')
        d4['whole_call_space_work']=progress
        d4['remaining_proof'][1]='Reuse compiled actual fringe and whole preparation scratch/caller bounds. Derive remaining boundary search/edit/splice/seeding and resumed-search/refinement lifetimes, plus initializer/registration/inert/cache/order/tree peaks. Compose persistent ADT ownership and dictionary occupied-key/request/repair/migration overlap; local scratch bounds alone are not total space.'
        d4['active_task_contract']['specific_missing_proof']=d4['remaining_proof'][1]+' Finish the SAME initialized-history SpaceTree and required fresh acceptance.'
        write(boundaryPath,boundary)
        ledger['updated_date']='2026-11-17';ledger['whole_call_space_work']=progress
        ledger['current_mathematical_progress']['whole_call_space_work']=progress
        ledger['completion_boundary']['sha256']=sha(boundaryPath.read_bytes())
        entry=next(p for p in ledger['active_mathematical_packets'] if p['id']=='D4')
        for key in ['remaining_proof','whole_call_space_work','active_task_contract']:entry[key]=deepcopy(d4[key])
        assert ledger['counts']==counts and ledger['major_obligation_closures']==closures and ledger['paper_claims']==claims
        write(ledgerPath,ledger);write(HERE/'WHOLE_SPACE_PROGRESS.json',progress)
        (HERE/'WHOLE_SPACE_PROGRESS.md').write_text('# Whole-call space proof: active\n\n'+summary+'\n\n'+
          'The [task contract](WHOLE_SPACE_PREPARE_TASK.json) names this necessary dependency of the unchanged [whole-call exit](CERTIFICATE_SPACE_FINAL_EXIT.md). The [source-bound review through 12](WHOLE_SPACE_STRATEGY_REVIEW_12.json) permits submissions 13-18 without resetting counters or adding implementation gates. Whole-paper verification remains open.\n',encoding='utf8',newline='\n')
        print(json.dumps(dict(modules=713,compiled_supporting_theorems=77,new_supporting_theorems=13,new_claim_or_major_closures=0,full_space_open=True)));return
    if mode=='record':
        assert ATTEMPT==6, 'The original strategy review is frozen; do not rewrite it.'
        target=check_target();reviewPath=HERE/'WHOLE_SPACE_STRATEGY_REVIEW.json';assert not reviewPath.exists()
        snapshots=HERE/'evidence/wholespace_review06';snapshots.mkdir(exist_ok=False)
        review=[]
        for n in range(1,7):
            folder=HERE/f'evidence/wholespace_{n:02d}';observation=read(folder/'observation.json')
            assert observation['unit']['MainPID']=='0' and observation['unit']['ActiveState'] in ['inactive','failed']
            outcome=folder/('diagnostic.json' if observation['diagnostic'] else 'failure.json')
            item=dict(attempt=n,compile_passed=bool(observation['diagnostic']),
              **{key+'_path':p.relative_to(HERE).as_posix() for key,p in [('manifest',folder/'sources.json'),('observation',folder/'observation.json'),('outcome',outcome)]},
              **{key+'_sha256':sha(evidence_bytes(p)) for key,p in [('manifest',folder/'sources.json'),('observation',folder/'observation.json'),('outcome',outcome)]})
            review.append(item)
        headers={}
        for p in HERE.glob('PaperWholeSpace*.lean'):
            (snapshots/p.name).write_bytes(p.read_bytes());headers[p.name]=declarations(p.read_bytes())
        write(reviewPath,dict(schema_version=1,reviewed_attempts=list(range(1,7)),next_attempts=list(range(7,13)),counter_reset=False,
          reviewed_target_sha256=sha((HERE/'WHOLE_SPACE_TARGETS.json').read_bytes()),required_final_header=target['required_final_header'],
          final_space_coefficient=target['final_space_coefficient'],frozen_procedures=target['frozen_procedures'],supporting_headers=headers,diagnostics=review,
          assessment=[
            '01: ownership-read proofs elaborated but current strict linter rejects deprecated if_pos/if_neg aliases; bodies repaired without theorem changes.',
            '02: actual clear correspondence was checked; completed-vertex record eta and strict simp normalization required repairs.',
            '03: frozen walk observation had an implicitly used proof binder; exact alpha-renaming repair is disclosed with failed source/log preservation.',
            '04: memo absence needed its concrete lookup equation before dependent elimination.',
            '05: grouping proof needed the current reverse permutation API and a propositional list membership rewrite.',
            '06: all 709 modules compile, including 56 supporting theorems; this is not a type/axiom/fresh imported-kernel acceptance.'
          ],new_strategy=[
            'Compose the now-frozen ACTUAL fringe input/walk/group/output/leave observations into one source-procedure space result; prove no memo/frame export and include dictionary temporary overlap.',
            'Prove local mutable member/outer updates on owned node/vertex fields, with at most a constant pending cell header before its recording fork; attach/copy/free it at actual source operations.',
            'Compose clear/collapse, boundary repair/reseed, resumed grouping/search, initializer/registration/cache/entry phases on SAME returned states.',
            'Use the complete initialized header and exact phase ownership/release data. Never infer total space from expected time or from a supplied total allocation budget.',
            'No more independent resident/dictionary acceptance packets; the only acceptance exit remains the full source-observable whole-call SpaceTree theorem.',
            'Review again before submission thirteen; preserve all statement headers, procedure freezes and resource safeguards.'
          ],partial_acceptance_allowed=False,whole_call_proof_complete=False,whole_paper_verified=False))
        summary=('Whole-space supporting round 06 compiles 709 modules and 56 new theorems. Owned node/vertex blocks reproduce actual source fields; local node deletion releases attached cell headers and actual child-field clear commutes with the owned procedure. Actual clear frames, real-certificate memo/ancestor stacks and every grouping prefix have derived support/count bounds. Actual combined fringe observations include an explicit local-scratch leave event; their composition, mutable edit/recording ownership, remaining phases and final initialized SpaceTree are still open. This is compile evidence only, no new accepted component or mathematical claim/major closure.')
        progress=dict(status='whole_call_space_proof_in_progress_supporting_compile_checked',summary=summary,
          source_manifest='bfs/formal/paper/evidence/wholespace_06/sources.json',source_manifest_sha256=sha((OUT/'sources.json').read_bytes()),
          diagnostic='bfs/formal/paper/evidence/wholespace_06/diagnostic.json',diagnostic_sha256=sha((OUT/'diagnostic.json').read_bytes()),
          modules=709,compiled_supporting_theorems=56,new_type_axiom_imported_kernel_acceptance=False,accepted_claim_or_major_closures=0,
          complete_final_header_preserved=True,full_algorithm_observations_complete=False,whole_call_proof_complete=False,whole_paper_verified=False,
          next_exit='bfs/formal/paper/CERTIFICATE_SPACE_FINAL_EXIT.md',strategy_review_sha256=sha(reviewPath.read_bytes()))
        ledgerPath=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(ledgerPath);counts=deepcopy(ledger['counts']);closures=deepcopy(ledger['major_obligation_closures'])
        assert counts['completed_major_mathematical_obligations']==4 and len(read(HERE/'claim_closures.json')['claims'])==12
        ledger['whole_call_space_work']=progress;ledger['current_mathematical_progress']['whole_call_space_work']=progress
        boundaryPath=ROOT/'bfs/PAPER_TASK_BOUNDARY.json';boundary=read(boundaryPath)
        next(p for p in boundary['dynamic_packets'] if p['id']=='D4')['whole_call_space_work']=progress
        assert ledger['counts']==counts and ledger['major_obligation_closures']==closures
        write(ledgerPath,ledger);write(boundaryPath,boundary);write(HERE/'WHOLE_SPACE_PROGRESS.json',progress)
        (HERE/'WHOLE_SPACE_PROGRESS.md').write_text('# Whole-call space proof: active\n\n'+summary+'\n\n'+
          'Next work follows the [complete exit](CERTIFICATE_SPACE_FINAL_EXIT.md) and [source-bound review](WHOLE_SPACE_STRATEGY_REVIEW.json). No narrower acceptance root is authorized by this round.\n',encoding='utf8',newline='\n')
        print(json.dumps(dict(recorded=True,modules=709,compiled_supporting_theorems=56,next_submission=7,new_acceptances=0)));return
    if mode=='workspace':
        history=activate_history()
        try:verify_accepted_record(HERE/'CERTIFICATE_SPACE_ACCEPTED.json')
        finally:history.close()
        parent=read(HERE/'evidence/certificatespacefinal_06/final_workspace_checks.json');oldArchives={a['path']:a for a in parent['archives']}
        inventory=[];archives=[]
        for p in physical():
            rel=p.relative_to(ROOT).as_posix();assert p.suffix.lower() not in {'.tex','.bib','.bbl','.pdf','.doc','.docx','.odt'}
            if p.suffix.lower()=='.lean':
                data=p.read_bytes();lines=len(data.splitlines());assert lines<=10000,(rel,lines)
                inventory.append(dict(path=rel,lines=lines,sha256=sha(data)))
            if p.suffix.lower()=='.zip':
                digest=sha(p.read_bytes())
                if rel in oldArchives and oldArchives[rel]['sha256']==digest:archives.append(oldArchives[rel]);continue
                count=0
                with zipfile.ZipFile(p) as z:
                    for item in z.infolist():
                        assert Path(item.filename).suffix.lower() not in {'.tex','.bib','.bbl','.pdf','.doc','.docx','.odt'}
                        if item.filename.lower().endswith('.lean'):assert len(z.read(item).splitlines())<=10000;count+=1
                archives.append(dict(path=rel,sha256=digest,lean_members=count))
        recoveries=[]
        for n in range(1,ATTEMPT+1):
            folder=HERE/f'evidence/wholespace_{n:02d}';data=evidence_bytes(folder/'sources.zip');launch=read(folder/'launch.json')
            assert sha(data)==launch['input_sha256'] and read(folder/'observation.json')['unit']['MainPID']=='0'
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                frozen=json.loads(z.read('sources.json'));assert frozen==read(folder/'sources.json')
                assert set(z.namelist())=={'sources.json'}|{'source/'+m+'.lean' for m in frozen['sources']}
                for module,item in frozen['sources'].items():assert sha(z.read('source/'+module+'.lean'))==item['sha256']
            recoveries.append(dict(attempt=n,input_sha256=launch['input_sha256'],source_bytes_verified=True))
        originals=parent['private_originals_preserved']
        for p,digest in originals.items():assert sha((ROOT/p).read_bytes())==digest
        history.close()
        ledger=read(ROOT/'bfs/COMPLETION_LEDGER.json');old=json.loads(git('show','HEAD:bfs/COMPLETION_LEDGER.json'))
        assert ledger['counts']==old['counts'] and ledger['major_obligation_closures']==old['major_obligation_closures']
        assert git('show','HEAD:bfs/formal/paper/claim_closures.json')==(HERE/'claim_closures.json').read_bytes()
        report,bfs,other=privacy()
        result=dict(status='passed',scope='BFS only: current draft/support source and storage checks, not a whole-space proof acceptance',
          physical_lean_files=len(inventory),largest_physical_lean=max(inventory,key=lambda x:x['lines']),line_cap=10000,
          all_current_Lean_and_archive_members_within_cap=True,archives=archives,attempt_source_recovery=recoveries,
          private_originals_preserved=originals,bfs_privacy_findings=bfs,other_project_privacy_findings=other,
          committed_path_guard=report,major_closures=4,registered_claim_closures=12,new_proof_acceptances=0,whole_paper_verified=False,whole_monorepo_ready=False)
        name='workspace_checks.json' if not (OUT/'workspace_checks.json').exists() else 'final_workspace_checks.json'
        write(OUT/name,result);print(json.dumps({k:result[k] for k in ['status','physical_lean_files','largest_physical_lean','bfs_privacy_findings','other_project_privacy_findings']}));return
    if mode in ['staged','postcommit']:
        revision=':' if mode=='staged' else 'HEAD:'
        proc=subprocess.Popen(['git','cat-file','--batch'],cwd=ROOT,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        try:
            for item in manifest['sources'].values():
                p=(HERE/item['path']).relative_to(ROOT).as_posix();proc.stdin.write((revision+p+'\n').encode());proc.stdin.flush()
                header=proc.stdout.readline().split();assert len(header)==3 and header[1]==b'blob'
                data=proc.stdout.read(int(header[2]));assert proc.stdout.read(1)==b'\n' and sha(data)==item['sha256']
        finally:proc.stdin.close();proc.stdout.close();assert proc.wait(timeout=20)==0
        if mode=='staged':
            assert all(p.startswith(b'bfs/') for p in git('diff','--cached','--name-only','-z').split(b'\0') if p)
            print(json.dumps(dict(staged_source_identity_verified=len(manifest['sources']),BFS_only_staged=True,new_acceptances=0)));return
        assert not git('status','--porcelain','--','bfs')
        assert all(p.startswith(b'bfs/') for p in git('diff-tree','--no-commit-id','--name-only','-r','-z','HEAD').split(b'\0') if p)
        size=0;files=0
        for row in git('ls-tree','-r','-l','-z','HEAD','--','bfs').split(b'\0'):
            if row:head,_=row.split(b'\t',1);size+=int(head.split()[3]);files+=1
        _,bfs,other=privacy()
        result=dict(commit=git('rev-parse','HEAD').decode().strip(),BFS_clean=True,committed_BFS_bytes=size,committed_BFS_MiB=size/1048576,
          committed_BFS_files=files,compile_checked_sources_match=len(manifest['sources']),new_accepted_components=0,bfs_privacy_findings=bfs,
          other_project_privacy_findings=other,largest_Lean=read(OUT/'workspace_checks.json')['largest_physical_lean'],whole_paper_verified=False)
        write(ROOT/f'tmp/bfs_wholespace_{ATTEMPT:02d}_postcommit.json',result);print(json.dumps(result));return
    assert mode=='recovery'
    retired={6:range(2,6),12:range(6,12),17:range(12,17),18:range(17,18),24:range(18,24),
      31:range(25,31),32:range(25,32),36:range(33,36),43:range(37,43),48:range(44,48),
      55:range(49,55),61:range(56,61),66:range(62,66),
      74:range(68,73),78:range(73,78),84:range(79,84)}[ATTEMPT]
    for n in retired:assert sha(evidence_bytes(HERE/f'evidence/wholespace_{n:02d}/sources.zip'))==read(HERE/f'evidence/wholespace_{n:02d}/launch.json')['input_sha256']
    check_target()
    if ATTEMPT in [12,17,18,24,31,32,36,43,48,55,61,66,84]:
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
    result=dict(status='passed',retired_source_inputs_recovered=len(retired),full_target_and_binder_repair_revalidated=True,new_acceptances=0,
      index_sha256=sha((HERE.parent/f'history/segments/wholespace-{ATTEMPT:02d}.index.json').read_bytes()),old_receipts_relabelled=False)
    write(OUT/'history_recovery_checks.json',result);print(json.dumps(result))
if __name__=='__main__':main()
