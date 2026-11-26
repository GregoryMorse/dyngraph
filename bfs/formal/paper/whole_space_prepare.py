"""Bounded supporting diagnostics for the SINGLE whole-call D4 space exit.

There is deliberately no partial-component acceptance route here. Freeze each
actual procedure observation before its corresponding proofs; the final root
must retain the complete initialized target and discharge every phase.
"""
from pathlib import Path
import hashlib,json,re,sys,zipfile
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import declarations
sha=lambda d:hashlib.sha256(d).hexdigest()
ENTRY_PROOF_REPAIR='WHOLE_SPACE_ENTRY_ALIAS_REPAIR.json'
ENTRY_OBSERVER='PaperWholeSpaceEntryHeap.lean'
def unfold_entry_alias(before):
    proof=b'order prepared := by\n    rw [(PaperRegistrationProgram.prepare_refines'
    assert before.count(proof)==1
    return before.replace(proof,b'order prepared := by\n    dsimp only [prepared]\n    rw [(PaperRegistrationProgram.prepare_refines')
def write(p,v):p.write_bytes((json.dumps(v,indent=2)+'\n').encode())
def evidence_bytes(p):
    from evidence_storage import activate_history,physical_file
    if physical_file(p):return p.read_bytes()
    history=activate_history()
    try:return p.read_bytes()
    finally:history.close()
def validate(n):
    assert 1<=n<=90,'Further whole-space submissions require a source-bound strategy review; never reset the counter.'
    if n<=6:return
    target=json.loads((HERE/'WHOLE_SPACE_TARGETS.json').read_bytes())
    for block in range(6,n,6):
        path=HERE/('WHOLE_SPACE_STRATEGY_REVIEW.json' if block==6 else f'WHOLE_SPACE_STRATEGY_REVIEW_{block}.json')
        review=json.loads(evidence_bytes(path))
        assert review['reviewed_attempts']==list(range(block-5,block+1)) and review['next_attempts']==list(range(block+1,block+7)) and not review['counter_reset']
        assert review['required_final_header']==target['required_final_header'] and review['final_space_coefficient']==target['final_space_coefficient']
        for name,item in review['frozen_procedures'].items():assert target['frozen_procedures'][name]==item
        for item in review['diagnostics']:
            for key in ['manifest','observation','outcome']:
                assert sha(evidence_bytes(HERE/item[key+'_path']))==item[key+'_sha256']
        for name,headers in review['supporting_headers'].items():
            current=declarations((HERE/name).read_bytes())
            assert all(current.get(k)==tuple(v) for k,v in headers.items())
def check_target():
    target=json.loads((HERE/'WHOLE_SPACE_TARGETS.json').read_bytes())
    for name,item in target['frozen_procedures'].items():assert sha((HERE/name).read_bytes())==item['sha256']
    for repair in target.get('procedure_repairs',[]):
        p=HERE/repair['path'];assert sha(p.read_bytes())==repair['sha256']
        r=json.loads(p.read_bytes());before=r['before_source_utf8'].encode();after=r['after_source_utf8'].encode()
        assert sha(before)==r['before_sha256'] and sha(after)==r['after_sha256']
        if repair['path']==ENTRY_PROOF_REPAIR:
            assert r['kind']=='unfold_local_alias_in_existing_proof' and r['module']==ENTRY_OBSERVER
            assert after==unfold_entry_alias(before)
            assert (HERE/'evidence/wholespace_00'/ENTRY_OBSERVER).read_bytes()==before
            assert target['frozen_procedures'][ENTRY_OBSERVER]['sha256']==sha(after)
        else:
            assert after==before.replace(b'if hp : F.later x then',b'if _hp : F.later x then').replace(b'F.decreases x hp\n',b'F.decreases x _hp\n')
        assert sha(evidence_bytes(HERE/r['failed_log']))==r['failed_log_sha256']
    header=declarations((HERE/'PaperCertificateSpaceMean.lean').read_bytes())['initialized_correct_mean'][1]
    assert header==target['accepted_initialized_header']
    assert target['required_final_header']==header+' \u2227\n        PaperWholeSpaceHistory.SpaceTree schedule'
    assert target['acceptance_requires_whole_call_space'] and not target['partial_acceptance_allowed']
    return target
def main():
    require_memory_budget(history=False);mode=sys.argv[1]
    if mode in ['review-24','review-30','review-36','review-42','review-48','review-54','review-60','review-66',
                'review-72','review-78','review-84']:
        block=int(mode.split('-')[1])
        validate(block)
        target=check_target()
        path=HERE/f'WHOLE_SPACE_STRATEGY_REVIEW_{block}.json'
        assert not path.exists()
        diagnostics=[]
        for n in range(block-5,block+1):
            folder=HERE/f'evidence/wholespace_{n:02d}'
            observed=json.loads(evidence_bytes(folder/'observation.json'))
            assert observed['unit']['MainPID']=='0' and observed['unit']['ActiveState'] in ['inactive','failed']
            outcome=folder/('diagnostic.json' if observed['diagnostic'] else 'failure.json')
            files={'manifest':folder/'sources.json','observation':folder/'observation.json','outcome':outcome}
            diagnostics.append(dict(attempt=n,compile_passed=bool(observed['diagnostic']),
              **{f'{key}_path':file.relative_to(HERE).as_posix() for key,file in files.items()},
              **{f'{key}_sha256':sha(evidence_bytes(file)) for key,file in files.items()}))
        latest=HERE/f'evidence/wholespace_{block:02d}'
        manifest=json.loads(evidence_bytes(latest/'sources.json'))
        roots,modules={24:(['PaperWholeSpaceRegistrationPeak'],733),30:(['PaperWholeSpaceEntryHeapBound'],738),
          36:(['PaperWholeSpaceOuterSpliceProof'],742),
          42:(['PaperWholeSpaceOuterSeed','PaperWholeSpaceOuterDrainProof','PaperWholeSpaceTaggedInventory'],752),
          48:(['PaperWholeSpaceSweepRefine','PaperWholeSpaceSweepCorrespondence','PaperWholeSpaceSweepPrefix',
            'PaperWholeSpaceInstalledPop','PaperWholeSpaceInitialFields','PaperWholeSpaceCutDrain'],765),
          54:(['PaperWholeSpaceSweepRefine','PaperWholeSpaceSweepCorrespondence','PaperWholeSpaceSweepInventory',
            'PaperWholeSpaceInstalledPop','PaperWholeSpaceInitialFields','PaperWholeSpaceCutDrain','PaperWholeSpaceBankPeak'],773),
          60:(['PaperWholeSpaceStoredAdvance','PaperWholeSpaceStoredLogical','PaperWholeSpaceDoneInventory',
            'PaperWholeSpaceSweepInventory','PaperWholeSpaceCutDrain','PaperWholeSpaceInitialFields','PaperWholeSpaceBankPeak'],780),
          66:(['PaperWholeSpaceStoredFinishMean','PaperWholeSpaceGroupingPeak','PaperWholeSpaceSweepInventory',
            'PaperWholeSpaceCutDrain','PaperWholeSpaceInitialFields','PaperWholeSpaceBankPeak'],786),
          72:(['PaperWholeSpaceInitialSearchMean','PaperWholeSpaceGraphInventoryEdits',
            'PaperWholeSpaceGroupingPeak','PaperWholeSpaceCutDrain','PaperWholeSpaceBankPeak'],797),
          78:(['PaperWholeSpaceInitialSearchMean','PaperWholeSpaceGraphInventoryEdits','PaperWholeSpaceBoundaryPrepare',
            'PaperWholeSpaceBoundarySeed','PaperWholeSpaceBoundaryResume','PaperWholeSpaceBankPeak'],805),
          84:(['PaperWholeSpaceInitialSearchMean','PaperWholeSpaceGraphInventoryEdits',
            'PaperWholeSpaceActiveSearch','PaperWholeSpaceBankPeak'],814)}[block]
        assert manifest['roots']==roots and len(manifest['sources'])==modules
        repairs={e['path'] for e in target.get('procedure_repairs',[])}
        for item in manifest['sources'].values():
            if block==30 and item['path']==ENTRY_OBSERVER and ENTRY_PROOF_REPAIR in repairs:
                correction=json.loads((HERE/ENTRY_PROOF_REPAIR).read_bytes())
                assert not diagnostics[-1]['compile_passed'] and correction['before_sha256']==item['sha256']
                assert sha((HERE/item['path']).read_bytes())==correction['after_sha256']
            else:
                assert sha((HERE/item['path']).read_bytes())==item['sha256']
        if diagnostics[-1]['compile_passed']:
            record=json.loads(evidence_bytes(latest/'diagnostic.json'))
            assert record['status']=='compile_only_no_acceptance'
            assert record['source_sha256']=={name:item['sha256'] for name,item in manifest['sources'].items()}
        assessment=[
            '19: four-bank resident and active-client space proof compiles. Initializer arithmetic needed an explicit residue alias and definitional equality.',
            '20: initializer space proof compiles. Registration bank instantiation needed a let binder reduced before introducing the observed point.',
            '21-23: the bank instantiation compiles. Registration heap proof elaboration is confined to reducing the two guards for the same tracked test and identifying the enlarged graph-size alias.',
            '24: the registration guard equalities use separate case proofs for the observer expression and returned state. Exact compile outcome is recorded below.',
            'All results in this block are supporting proof evidence. The complete space theorem keeps the original initialized header and coefficient.'
          ]
        strategy=[
            'Use exact source cache ascent, descent and at-zero normalization to bound private frames and the node/write peak. Reuse the proved leaf-collapse rule and actual registered-count bound.',
            'Derive a certificate-key inventory from actual node, cell and vertex lifetimes at the source phase boundaries. Instantiate the dictionary law at calls and account for retained scratch. Reuse the existing standard model and avoid building a second per-field store.',
            'Join initializer, actual registration/inert/active branches, core scratch and cache on the same successive states. Prove release of phase-local scratch and introduce the complete SpaceTree theorem before requesting full acceptance.',
            'Submit the exact initialized exit when all phase coverage and lifetime proofs are present. Review again before 31 without changing the theorem or resetting counters.'
          ]
        if block==30:
            assessment=[
              '25-26: execute the actual cache observer. The proof needed the zero-slot collapse equality and numeral bound stated explicitly.',
              '27: the cache walk and normalization module compiles. The caller proof hit the default weak-head reduction limit.',
              '28: explicit unfolding verifies that the cache observation returns exactly the installed machine and tip. The caller bound still triggers reduction of the whole edited state.',
              '29: factoring the proof over the before/after certificate models and isolating arithmetic removed the reduction timeout. The remaining reported error was a namespace qualification in the graph-size formula.',
              '30: the complete cache caller and combined core bounds compile. The new entry observer requires unfolding its local prepared alias in an existing correctness proof. Preserve the rejected bytes and log and pin the exact one-line proof repair.',
              'These observations do not cover all certificate words. No claim or whole-call acceptance is awarded for them.'
            ]
            strategy=[
              'Check the existing diagnostics for the guarded heap schedule. Preserve its exact observations, then reuse them when joining all entry phases.',
              'Produce a finite occupied-key inventory for the in-scope certificate structures. The existing representation equalities constrain queried locations and are insufficient alone to exclude extra occupied keys. Derive support from canonical initialization and the actual writes, clears and returns, or instantiate the existing sparse ADT with a proved complete key support.',
              'Use the known node peak, vertex membership and caller control to bound retained records together with request/copy/resize and required scratch at each phase. Verify release against actual returns and clears so history length does not enter the space bound.',
              'Join the initializer and every guarded step into the literal initialized SpaceTree before requesting final audit. Keep the coefficient, prior correctness and time conclusions, current resource safeguards and exact source hashes. Review again before 37.'
            ]
        if block==36:
            assessment=[
              '31–32: prove the raw certificate node-heap bound over the actual guarded schedule.',
              '33–34: isolate the outer list retention of the detached slot and derive its two-key release. The local proofs needed explicit reductions of the default write, frame and insertion equalities.',
              '35: the local release and both splice branches compile. The count of keys in the actual logical record list needs the explicit decidability witness used by its filter.',
              '36: check the exact record projection on both the inserted and returned splice states, reusing the dictionary uniqueness invariant. See the source-bound outcome below.',
              'The stale-key lemma is a concrete operation-level gap in the raw representation. It does not claim a counterexample over legal whole graph histories. These diagnostics close no new paper claim.'
            ]
            strategy=[
              '37–38: carry the outer-list support through the actual pop, split and clear/reset callers. Derive the detach side conditions from the existing live-order invariant, and prove corresponding output and the request increment. Start from the canonical empty row.',
              '39–40: state the complete simultaneous record inventory at the existing phase boundaries, using the node and live-vertex bounds. Combine it with the checked dictionary request/resize and scratch lifetime laws; do not add a second encoded store.',
              '41–42: compose initialization and every guarded call on the same schedule into the frozen SpaceTree, then run fresh exact-type, axiom and imported-kernel checks if the full root is ready. At the end of the block, record any unclosed literal goal before any further attempt.'
            ]
        if block==42:
            assessment=[
              '37–40: check the guarded partition pop and split against the existing empty-cell tests and prove their exact request increments. The seed proof needed explicit reduction of the empty-case and repeated-append state.',
              '41: use separate proof roots for the seeded row, cut drain and key count, so independent diagnostics are retained. The seed and live-front proofs compile. The tag-only frame accepts a larger set of columns than the eight defined fields.',
              '42: the caller comparison outside the outer row and the count of occupied records in the eight defined certificate fields compile. The drain proof needs explicit aliases for its first and recursive cost projections and a reduced empty-program result.',
              'The complete initialized SpaceTree still requires the installed certificate-machine wrappers, a provenance invariant for all occupied record families and simultaneous phase accounting.'
            ]
            strategy=[
              '43–44: carry checked row support through the actual certificate-machine pop/split and prepare/drain/reseed wrappers. Establish legal-key provenance from canonical initialization and the existing write addresses, including unused columns, member vertex/cell rows and position/index keys.',
              '45–46: combine initialized entry occupancies with the checked absolute graph/request envelope and simultaneous scratch and repair observations. Account for every retained family at initialization, entry, preparation, maintenance and return. Derive released storage from executed transitions.',
              '47–48: close the literal initialized SpaceTree and audit its final root if all phase cases are proved. Record the exact remaining hypotheses or cases before any further submission. No new lower-level acceptance criterion.'
            ]
        if block==48:
            assessment=[
              '43–46: verify the cut drain, installed pop and split, initial seed, and a joint count for all certificate fields and the live outer row. The count is at most ten per allocated node plus two, after deriving the unused-field invariant from the actual initial program.',
              '47 exposed a proof-only let-binder issue in the local split cost transfer. 48 compiles the actual neighbor grouping and repeated split. It derives live and fresh slot conditions from pending groups, proves field agreement with the source sweep and proves the two-family count at each completed split.',
              'The unchanged SpaceTree requires the remaining record families and in-flight request points, composition through search and maintenance, and the initialized history. Local closure and bounded diagnostics give no acceptance credit.'
            ]
            strategy=[
              '49–50: finish any residual sweep proof goals. Establish the member-row and owner-key inventory from actual vertex addresses and live cell headers, and account for temporary group and position keys at their actual reset or release points.',
              '51–52: compose the installed cut, pop and neighbor-pass clients into the stored advance and repeated search. Connect the entry and returned states to the existing graph-level correctness and node bounds. Derive simultaneous request and resize occupancy from actual prefix record bounds.',
              '53–54: join the remaining entry, preparation, maintenance and return cases in the frozen initialized SpaceTree and run fresh source/type/axiom/kernel checks if that root is complete. Record any actual unclosed cases and review before submission 55.'
            ]
        if block==54:
            assessment=[
              '49 compiles the per-request resize law and the four-bank peak bound using actual request-boundary occupancies. '
              '50 and 51 found case syntax and reduction errors. 52 compiles the canonical member and owner footprint '
              'and the complete member transfer/seed batch.',
              '53 compiles the installed split preservation through the transfer, outer splice, node fork and cell map. '
              'The sweep inventory hit a reserved binder and a deprecated rewrite lemma.',
              ('54 compiles the combined inventory at every completed sweep prefix. It derives registered hits from the original tree '
               'and preserves its vertex multiset through pending refinements.' if diagnostics[-1]['compile_passed'] else
               '54 retains a checked installed split and the exact remaining sweep inventory diagnostics. '
               'The final whole-call target and all previous checked statements are unchanged.'),
              'The remaining bridge is the stored search and initialized schedule. A prefix bound on named certificate rows '
              'does not alone count other occupied keys or simultaneous scratch.'
            ]
            strategy=[
              '55–56: use the existing installed pop and sweep in the reply-driven shape of PaperStoredSearchAdvance.advance '
              'and PaperStoredSearchWord.finish. Derive returned source state, counters and the node/outer/member footprint '
              'at each actual search-step boundary. Close any remaining sweep-prefix diagnostics here. '
              'The output is a single search continuation over the installed clients.',
              '57–58: derive the done/position and graph-row occupancies from their actual keyed representations, and '
              'show that the grouping reset clears the touched tag-8 heads. Apply the existing dictionary law to each '
              'actual split or reset with its entry count and local request bound, then take the maximum over the repeated '
              'search. Reuse the proved caller scratch bounds. The output is a simultaneous bound for the complete stored-search phase.',
              '59–60: compose the initialization, entry, preparation, search, maintenance and return bounds on the actual '
              'schedule. Prove the unchanged SpaceTree and complete initialized header, with finite word margins and the '
              'same reply-driven cost law. Run exact type, allowed-axiom and imported-kernel checks if that root is complete. '
              'Review before 61 without changing target scope or counting compile diagnostics as acceptance.'
            ]
        if block==60:
            assessment=[
              '55 compiles the completed-prefix inventory. 56–57 compose the installed four-bank pop and prove the '
              'semantic successor and exact source fields. The checked word proof needed normalized local aliases.',
              '58 compiles the full stored advance and its actual degree-linear retained-seed mean. '
              '59 compiles the full done-bank key proof. The ordered-sweep transfer needed an explicit certificate-shape witness.',
              ('60 compiles the shared order/shape and completed-leaf model transfer for the exact installed successor.'
               if diagnostics[-1]['compile_passed'] else
               '60 retains the exact logical successor diagnostic and independent checked advance and done-bank roots.'),
              'The unchanged whole-call theorem still needs repeated stored search, the remaining key lifetimes, '
              'simultaneous overlap and initialized phase composition. No supporting result is a whole-call acceptance.'
            ]
            strategy=[
              '61–62: close any residual shared-order proof goals. Use the checked live model to compose the actual '
              'stored peek, reach and release-aware advance in a fuel-bounded finish. Derive the new continuation '
              'work bound from distinct removed vertices and the actual final test, using the same row/counter facts. '
              'The output is a single checked finish with exact returned banks and a terminal correctness witness.',
              '63–64: prove request-boundary occupancy of the actual stored finish. Carry the done-row count and '
              'prove the member frame across pop and grouping. Derive graph-row and position support from their '
              'existing models and the tag-8 reset from its executed writes. Use per-call entry counts and the '
              'existing dictionary peak law with caller scratch; do not accumulate occupied keys by total requests.',
              '65–66: compose the reused initialization, registration, transition, active certificate and maintenance '
              'footprint bounds with the stored finish on the actual initialized schedule. Prove the unchanged '
              'SpaceTree before running exact type, allowed-axiom and imported-kernel acceptance. Review before 67 '
              'if any exact case is still open.'
            ]
        if block==66:
            assessment=[
              '61 compiles the actual release-aware advance with the full logical successor and done-key support. '
              '62 compiles terminal source correctness and the distinct-candidate charge. '
              '63 and 64 resolve terminal branch elaboration, retained-seed instantiation and the source work envelopes.',
              '65 compiles the complete stored continuation, dictionary observation and grouping scratch key lifetime. '
              'Grouping changes only touched heads and restores every incoming lookup under its no-heads invariant.',
              ('66 sharpens the actual call bound to 1152 times the remaining-row envelope, and derives its n+2m+1 bound '
               'from the graph rows. This leaves room in the fixed coefficient for caller scratch and resident records.'
               if diagnostics[-1]['compile_passed'] else
               '66 retains the exact diagnostic for the graph normalization and sharpened constant. The 65 receipt is '
               'still bound to its original source bytes and statement.'),
              'The unchanged whole-call exit still requires an initial/returned inventory, the actual call composition, '
              'and all transient state in initialization and updates. The continuation peak depends on actual incoming occupancy.'
            ]
            strategy=[
              '67–68: derive the incoming and returned per-bank cardinalities through the actual stored step and finish. '
              'Carry canonical member fields through the pop and the protected grouping frame; use recovery of every '
              'head lookup after reset, actual done membership, and legal row keys from graph edits. Discharge '
              'position and memo support from the existing representation and executed resets.',
              '69–70: install the checked finish in initialization and correction/resume on the same returned records, '
              'cursors and registers. Combine the checked graph-normalized in-flight bank bound and explicit caller '
              'scratch with the initialized source schedule and the prior node/maintenance bounds. '
              'Use graph-size bounds for storage carried between calls, never accumulated calls over a history.',
              '71–72: prove the unchanged initialized SpaceTree over all registration, inert and active phases. '
              'Run exact type, allowed-axiom and imported-kernel acceptance for the literal full target when proved. '
              'Review any remaining exact obligation before attempt 73.'
            ]
        if block==72:
            assessment=[
              '67–70 tested exact compatibility of the stored advance, seed, graph write and recursive inventory proofs. '
              'The retrieved logs cover field-frame, reduction and reply alignment failures.',
              '71 compiles the actual initialized member invariant, its propagation through the release-aware advance '
              'and finish, and the graph row-bank support and occupancy bounds.',
              ('72 compiles the joined initialized certificate search through its actual seed, front, root advance, '
               'and complete search clients, with expected cost and a conservative peak for the four dictionaries.'
               if diagnostics[-1]['compile_passed'] else
               '72 freezes the joined initialized certificate search and records its exact elaboration results. '
               'The attempt-71 inventory proof remains checked against its original inputs.'),
              'The certificate search is one initializer phase. The complete initialized SpaceTree still needs the '
              'active correction/resume path, all persistent key families and the caller scratch of every phase.'
            ]
            strategy=[
              '73–74: close the initializer search proof and tighten its bank peak using the actual seed requests '
              'and the degree of the root. Derive the word-bound normalization from graph occupancy. Feed the '
              'returned records, cursors and register values into the remaining initializer phases.',
              '75–76: connect the active correction and reseeding boundary to the checked finish. Reuse the '
              'existing actual correction and maintenance proofs to carry the live key families, paying resets '
              'and counting retained scratch at the same peak. Use existing dictionary laws and avoid a second field store.',
              '77–78: compose the whole initialized schedule, including registration and inert calls, at the '
              'unchanged coefficient and statement. Run fresh exact-type, axiom and imported-kernel checks '
              'for the complete root once proved. Record a source-bound review before any further attempt.'
            ]
        if block==78:
            assessment=[
              '73 and 74 check the composed release-aware initial certificate search. Attempt 74 derives its actual '
              'request bound and normalizes simultaneous four-bank space against graph size.',
              '75 freezes the release-aware active-boundary program with the installed drain, correct and resume. '
              '76 and 77 check the reconstruction reset, canonical drain, ordered reseed and the exact continuation '
              'on correction returns. Their recorded failures identified type alignment, elaboration and proof syntax.',
              ('78 compiles the active preparation composition and the returned-record proofs for reseeding and '
               'resumption. The drain release is in the actual preparation code, between reconstruction and collection.'
               if diagnostics[-1]['compile_passed'] else
               '78 records the exact active preparation compile outcome. The checked interfaces in other modules '
               'retain their original inputs and results.'),
              'The correction return and whole initialized schedule have open obligations. The resume theorem '
              'requires the actual correction to establish the entry representation and its expected cost.'
            ]
            strategy=[
              '79–80: retain the already checked preparation and reseed. Prove precise untouched-key and erase-only '
              'frames for the existing collect, discovery and surgery clients. The exact needs are the legal '
              'certificate fields, canonical members, sparse outer ownership, memo and group-head absence, and '
              'done-key support. Use the proved primitive write frames and existing source correspondence.',
              '81–82: instantiate the actual correction returns and cost. Connect them to the verified resume and '
              'thread the returned records, registers and inventory into the existing post-search maintenance. '
              'Apply the same framing to the initialized search through cache and positions.',
              '83–84: compose initialized, registered, inert and active call lifetimes in the unchanged SpaceTree '
              'and coefficient. Run exact type, allowed-axiom and imported-kernel checks once the complete root '
              'is proved. Identify any remaining exact gap before attempting 85.'
            ]
        if block==84:
            assert diagnostics[1]['compile_passed']
            assessment=[
              '79 identified elaboration limits in the collapse frame. 80 compiles the exact collect and surgery '
              'key effects and strengthens the active preparation on its unchanged executable.',
              '81 and 82 identified scope, syntax and arithmetic elaboration issues in joining the correction '
              'phases. 83 compiles correct_returns and corrected_entry on the actual correction banks and counters, '
              'then reports the remaining active-search capacity bridge.',
              ('84 compiles the composed active correction and continuation, including expected work and the '
               'returned canonical/countable certificate inventory. The request and capacity arithmetic uses the '
               'original prefix, old records and same returned stores.' if diagnostics[-1]['compile_passed'] else
               '84 preserves the exact checked correction and continuation entry, and records the remaining '
               'failure when calling the active continuation theorem.'),
              'The initialized simultaneous-space target and its acceptance remain open.'
            ]
            strategy=[
              '85–86: finish any remaining active join error. Use the existing ADT frames to prove scratch absence, '
              'cache and position support at the actual post-search boundary. Establish the same invariant '
              'after initialization and registration. Paper dependencies: LEX:thm:correct, LEX:extra:cache, '
              'LEX:extra:setup, LEX:extra:registration and S03.maintenance.',
              '87–88: compose initial, inert, registration and active phase footprints with their actual caller '
              'scratch live intervals. Use the existing dictionary migration and graph/certificate occupancy laws. '
              'Carry the selected inventory through the same initialized schedule. Paper dependencies: '
              'LEX:complexity:certificate_space and S04.space.',
              '89–90: derive the frozen SpaceTree exit and run fresh source, type, allowed-axiom and imported-kernel '
              'verification. Review any exact remaining gap before a further submission.'
            ]
        current_headers={q.name:declarations(q.read_bytes()) for q in HERE.glob('PaperWholeSpace*.lean')
          if block not in [72,78,84] or q.stem in manifest['sources']}
        if block in [54,60,66,72,78,84] and not diagnostics[-1]['compile_passed']:
            compile_failure=json.loads(evidence_bytes(latest/'failure.json'))
            for label in compile_failure['failed_modules']:
                current_headers.pop(label.removeprefix('compile_')+'.lean',None)
            for module in compile_failure['skipped_dependent_modules']:
                current_headers.pop(module+'.lean',None)
        write(path,dict(schema_version=1,reviewed_attempts=list(range(block-5,block+1)),next_attempts=list(range(block+1,block+7)),
          counter_reset=False,reviewed_target_sha256=sha((HERE/'WHOLE_SPACE_TARGETS.json').read_bytes()),
          required_final_header=target['required_final_header'],final_space_coefficient=target['final_space_coefficient'],
          frozen_procedures=target['frozen_procedures'],
          supporting_headers=current_headers,
          diagnostics=diagnostics,assessment=assessment,new_strategy=strategy,
          author_scope_correction_applies=True,per_field_implementation_required=False,
          partial_acceptance_allowed=False,new_claim_or_major_closures=0,whole_call_proof_complete=False,
          whole_paper_verified=False))
        validate(block+1)
        print(json.dumps(dict(reviewed_submissions=list(range(block-5,block+1)),next_submissions=list(range(block+1,block+7)),
          latest_compile_passed=diagnostics[-1]['compile_passed'],source_bound=True,counter_reset=False)))
        return
    if mode=='review-18':
        validate(18);target=check_target();p=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_18.json';assert not p.exists()
        records=[]
        for n in range(13,19):
            folder=HERE/f'evidence/wholespace_{n:02d}';observed=json.loads(evidence_bytes(folder/'observation.json'))
            assert observed['unit']['MainPID']=='0' and observed['unit']['ActiveState'] in ['inactive','failed']
            outcome=folder/('diagnostic.json' if observed['diagnostic'] else 'failure.json')
            records.append(dict(attempt=n,compile_passed=bool(observed['diagnostic']),
              **{key+'_path':q.relative_to(HERE).as_posix() for key,q in [('manifest',folder/'sources.json'),('observation',folder/'observation.json'),('outcome',outcome)]},
              **{key+'_sha256':sha(evidence_bytes(q)) for key,q in [('manifest',folder/'sources.json'),('observation',folder/'observation.json'),('outcome',outcome)]}))
        latest=json.loads(evidence_bytes(HERE/'evidence/wholespace_18/diagnostic.json'))
        manifest=json.loads(evidence_bytes(HERE/'evidence/wholespace_18/sources.json'))
        assert latest['status']=='compile_only_no_acceptance' and len(manifest['sources'])==726
        assert sum(len(v) for n,v in manifest['theorem_names'].items() if n.startswith('PaperWholeSpace'))==139
        assert latest['source_sha256']=={n:e['sha256'] for n,e in manifest['sources'].items()}
        for item in manifest['sources'].values():assert sha((HERE/item['path']).read_bytes())==item['sha256']
        write(p,dict(schema_version=1,reviewed_attempts=list(range(13,19)),next_attempts=list(range(19,25)),counter_reset=False,
          reviewed_target_sha256=sha((HERE/'WHOLE_SPACE_TARGETS.json').read_bytes()),required_final_header=target['required_final_header'],
          final_space_coefficient=target['final_space_coefficient'],frozen_procedures=target['frozen_procedures'],
          supporting_headers={q.name:declarations(q.read_bytes()) for q in HERE.glob('PaperWholeSpace*.lean')},diagnostics=records,
          assessment=[
            '13-16: source-controlled boundary/resume allocation observations were preserved while proof elaboration and arithmetic normalization were repaired. The source manifests and exact failed outcomes below remain recoverable; no old pass was relabelled.',
            '17: all 723 modules / 127 supporting theorems compile. Actual preparation, correction and resumed-search allocation observations are normalized to at most 524288*(edited graphSize+1). This is not a full ownership/lifetime execution.',
            '18: all 726 modules / 139 supporting theorems compile. Twelve new results cover actual lookup/erase frames, request/repair/returned-table overlap and reply-driven dictionary clients for every seed.',
            'The necessary dictionary gap was specific: the real post-request state has the old cursor and changed key count, so the accepted resident Model.cap_eq cannot be assumed there. Rows mass and resize space are now proved without that false intermediate premise.',
            'No new exact-type/axiom/imported-kernel acceptance, component acceptance, paper claim or major obligation closes in this supporting review.'
          ],new_strategy=[
            'Use existing justified record/list/dictionary operation laws. Do not add a second dictionary, per-field store, Python, host allocator, ABI or compiler proof as a gate.',
            'Compose the compiled actual core footprint observations with the accepted persistent node/member/index support, and state the mathematical phase-local allocation/release semantics. Derive every retained scratch export and release from actual procedures; a bare exitArena definition does not discharge no-escape.',
            'Instantiate the full request/repair law on actual caller key counts and requests, including overlap with persistent records and caller scratch. Do not substitute a hypothetical future occupancy or total-space contract.',
            'Cover remaining initialization, endpoint registration, inert dispatch, cache, order/tree maintenance and paid reset only insofar as the manuscript space measure includes their records. Identify reused exact source procedures and prove their footprint and lifetime facts.',
            'Compose these results through the SAME initialized schedule and prove the unchanged SpaceTree and complete final header before requesting full acceptance. Retain the finite-word and standard-model hypotheses; do not infer space from expected time.',
            'Review before submission twenty-five. The six-submission block is a bounded proof-attempt budget, not permission for six new acceptance packets or a promise that all paper obligations close in six turns.'
          ],author_scope_correction_applies=True,per_field_implementation_required=False,partial_acceptance_allowed=False,
          new_claim_or_major_closures=0,whole_call_proof_complete=False,whole_paper_verified=False))
        validate(19)
        print(json.dumps(dict(reviewed_submissions=list(range(13,19)),next_submissions=list(range(19,25)),source_bound=True,counter_reset=False,partial_acceptance_allowed=False)));return
    if mode=='review-12':
        validate(12);target=check_target();p=HERE/'WHOLE_SPACE_STRATEGY_REVIEW_12.json';assert not p.exists()
        records=[]
        for n in range(7,13):
            folder=HERE/f'evidence/wholespace_{n:02d}';observed=json.loads(evidence_bytes(folder/'observation.json'))
            assert observed['unit']['MainPID']=='0' and observed['unit']['ActiveState'] in ['inactive','failed']
            outcome=folder/('diagnostic.json' if observed['diagnostic'] else 'failure.json')
            records.append(dict(attempt=n,compile_passed=bool(observed['diagnostic']),
              **{key+'_path':q.relative_to(HERE).as_posix() for key,q in [('manifest',folder/'sources.json'),('observation',folder/'observation.json'),('outcome',outcome)]},
              **{key+'_sha256':sha(evidence_bytes(q)) for key,q in [('manifest',folder/'sources.json'),('observation',folder/'observation.json'),('outcome',outcome)]}))
        latest=json.loads(evidence_bytes(HERE/'evidence/wholespace_12/diagnostic.json'))
        manifest=json.loads(evidence_bytes(HERE/'evidence/wholespace_12/sources.json'))
        assert latest['status']=='compile_only_no_acceptance' and len(manifest['sources'])==713
        assert latest['source_sha256']=={n:e['sha256'] for n,e in manifest['sources'].items()}
        for item in manifest['sources'].values():assert sha((HERE/item['path']).read_bytes())==item['sha256']
        write(p,dict(schema_version=1,reviewed_attempts=list(range(7,13)),next_attempts=list(range(13,19)),counter_reset=False,
          reviewed_target_sha256=sha((HERE/'WHOLE_SPACE_TARGETS.json').read_bytes()),required_final_header=target['required_final_header'],
          final_space_coefficient=target['final_space_coefficient'],frozen_procedures=target['frozen_procedures'],
          supporting_headers={q.name:declarations(q.read_bytes()) for q in HERE.glob('PaperWholeSpace*.lean')},diagnostics=records,
          assessment=[
            '07-08: fringe bound proof normalization and one redundant strict simp argument; 09 compiles all 710 modules and 64 supporting theorems.',
            '10: actual cut/drain/collect frame observations compile. Bounds needed equation-driven match reduction, complete singleton-membership normalization and an equality rewrite.',
            '11: all but one collection-output proof goal passed; record projection normalization was missing. No mathematical counterexample was found.',
            '12: all 713 modules / 77 supporting theorems compile. Actual stored-order preparation scratch is at most 65536*(old graphSize+1), including nested clear frames and overlapping held/output rows. No supplied space/visit/cost budget.',
            'This is compile-only supporting evidence. Remaining dictionary caller overlap and persistent ownership are separate terms; whole-call SpaceTree and full-paper verification are open.'
          ],new_strategy=[
            'Reuse the proved preparation/fringe footprint and actual OLD-caller graph bound. Do not rebuild this phase or demand a second field-store implementation.',
            'Derive remaining boundary search/edit/splice and reseeding footprints from the actual control flow and held-row invariants; reuse the proved named-seeding continuation bound.',
            'Compose resumed search/refinement footprints with accepted exact node peaks and justified ADT allocation/release laws, then remaining initializer/registration/inert/cache/order/tree phases.',
            'A deterministic operation count can bound allocations only after proving the corresponding per-procedure footprint. Expected time alone, a Result.words annotation or a supplied total allocation budget is insufficient.',
            'Compose occupied-key/request/repair/migration overlap on the SAME returned states and prove the unchanged initialized SpaceTree conclusion. No smaller acceptance root or new backend requirement.',
            'Review again before submission nineteen; retain all frozen headers, source-size rules and memory safeguards.'
          ],author_scope_correction_applies=True,per_field_implementation_required=False,partial_acceptance_allowed=False,
          new_claim_or_major_closures=0,whole_call_proof_complete=False,whole_paper_verified=False))
        validate(13)
        print(json.dumps(dict(reviewed_submissions=list(range(7,13)),next_submissions=list(range(13,19)),source_bound=True,counter_reset=False,partial_acceptance_allowed=False)));return
    if mode=='repair-walk-binder':
        target=check_target();p=HERE/'PaperWholeSpaceWalk.lean';before=p.read_bytes()
        failed=HERE/'evidence/wholespace_03/compile_PaperWholeSpaceWalk.log'
        assert 'Variable name `hp` is not explicitly referenced' in failed.read_text()
        after=before.replace(b'if hp : F.later x then',b'if _hp : F.later x then').replace(b'F.decreases x hp\n',b'F.decreases x _hp\n')
        assert before!=after and target['frozen_procedures'][p.name]['sha256']==sha(before)
        repair=HERE/'WHOLE_SPACE_WALK_BINDER_REPAIR.json';assert not repair.exists()
        write(repair,dict(kind='alpha_rename_of_implicit_termination_proof_binder',before_source_utf8=before.decode(),after_source_utf8=after.decode(),
          before_sha256=sha(before),after_sha256=sha(after),failed_log=failed.relative_to(HERE).as_posix(),failed_log_sha256=sha(failed.read_bytes()),
          no_model_header_cost_space_or_control_flow_change=True,original_source_never_passed_strict_linter=True))
        original=(HERE/'WHOLE_SPACE_TARGETS.json').read_bytes();snapshot=HERE/'evidence/wholespace_00/targets_before_walk_binder_repair.json'
        assert not snapshot.exists();snapshot.write_bytes(original)
        p.write_bytes(after);target['frozen_procedures'][p.name]['sha256']=sha(after)
        target.setdefault('procedure_repairs',[]).append(dict(path=repair.relative_to(HERE).as_posix(),sha256=sha(repair.read_bytes())))
        write(HERE/'WHOLE_SPACE_TARGETS.json',target);check_target()
        print(json.dumps(dict(repair=repair.name,only_implicit_proof_binder_renamed=True,full_target_unchanged=True)));return
    if mode=='repair-entry-alias':
        validate(30)
        target=check_target()
        p=HERE/ENTRY_OBSERVER
        before=p.read_bytes()
        after=unfold_entry_alias(before)
        failed=HERE/'evidence/wholespace_30/compile_PaperWholeSpaceEntryHeap.log'
        error=evidence_bytes(failed)
        assert b'Tactic `rewrite` failed: Did not find an occurrence' in error and b'order prepared' in error
        manifest=json.loads(evidence_bytes(HERE/'evidence/wholespace_30/sources.json'))
        assert sha(before)==manifest['sources']['PaperWholeSpaceEntryHeap']['sha256']
        assert target['frozen_procedures'][p.name]['sha256']==sha(before)
        repair=HERE/ENTRY_PROOF_REPAIR
        snapshot=HERE/'evidence/wholespace_00/targets_before_entry_alias_repair.json'
        assert not repair.exists() and not snapshot.exists()
        write(repair,dict(kind='unfold_local_alias_in_existing_proof',module=p.name,
          before_source_utf8=before.decode(),after_source_utf8=after.decode(),before_sha256=sha(before),after_sha256=sha(after),
          failed_log=failed.relative_to(HERE).as_posix(),failed_log_sha256=sha(error),
          no_model_header_cost_space_or_control_flow_change=True,prior_input_failed=True))
        snapshot.write_bytes((HERE/'WHOLE_SPACE_TARGETS.json').read_bytes())
        p.write_bytes(after)
        target['frozen_procedures'][p.name]['sha256']=sha(after)
        target.setdefault('procedure_repairs',[]).append(dict(path=repair.name,sha256=sha(repair.read_bytes())))
        write(HERE/'WHOLE_SPACE_TARGETS.json',target)
        check_target()
        print(json.dumps(dict(repair=repair.name,only_local_alias_unfolded_in_proof=True,full_target_unchanged=True)))
        return
    if mode=='freeze-procedure':
        target=check_target();name=sys.argv[2]
        assert re.fullmatch('PaperWholeSpace[A-Za-z]+\\.lean',name) and name not in target['frozen_procedures']
        p=HERE/name;data=p.read_bytes();assert 'theorem' not in declarations(data)
        assert all(kind!='theorem' for kind,_ in declarations(data).values())
        before=(HERE/'WHOLE_SPACE_TARGETS.json').read_bytes()
        out=HERE/'evidence/wholespace_00';revision=len(target['frozen_procedures'])
        snapshot=out/f'targets_before_procedure_{revision:02d}.json';assert not snapshot.exists();snapshot.write_bytes(before)
        (out/name).write_bytes(data)
        target['frozen_procedures'][name]=dict(sha256=sha(data),freeze_stage='before this procedure observation supporting proofs')
        target.setdefault('procedure_freeze_extensions',[]).append(dict(previous_target_sha256=sha(before),added=name,final_header_and_coefficient_unchanged=True))
        write(HERE/'WHOLE_SPACE_TARGETS.json',target);check_target()
        print(json.dumps(dict(frozen_procedure=name,previous_target_preserved=True,final_target_not_weakened=True,target_sha256=sha((HERE/'WHOLE_SPACE_TARGETS.json').read_bytes()))));return
    if mode=='freeze':
        target=HERE/'WHOLE_SPACE_TARGETS.json';assert not target.exists()
        out=HERE/'evidence/wholespace_00';out.mkdir(exist_ok=False)
        p=HERE/'PaperWholeSpaceOwned.lean';data=p.read_bytes();(out/p.name).write_bytes(data)
        old=declarations((HERE/'PaperCertificateSpaceMean.lean').read_bytes())['initialized_correct_mean'][1]
        write(target,dict(schema_version=1,card='wholespace',paper_claim_ids=['LEX:complexity:certificate_space','LEX:thm:complexity','LEX:extra:reclamation'],
          obligation_ids=['S01.model','S03.maintenance','S04.space'],acceptance_requires_whole_call_space=True,partial_acceptance_allowed=False,
          accepted_initialized_header=old,required_final_header=old+' \u2227\n        PaperWholeSpaceHistory.SpaceTree schedule',
          final_space_coefficient=1048576,
          required_SpaceTree_semantics='Every initialization and registration/inert/active call point: owned persistent and required temporary certificate words <=1048576*(the edited graph/enlarged-universe graphSize+1), with explicit release and observational correspondence to the SAME verified pseudocode. No future ownership, cost, visits or space premise.',
          frozen_procedures={p.name:dict(sha256=sha(data),freeze_stage='before ownership read/release and reclaim proofs')},
          observation_freeze_policy='Freeze additional whole-call procedure observations before their own proofs; existing frozen bytes and complete final header cannot be weakened.',
          full_algorithm_observations_complete=False,whole_call_proof_complete=False,whole_paper_verified=False))
        driver=(HERE/'evidence/certificate_space_diagnostic_driver_v1.py').read_bytes()
        oldFolder=b'codex-bfs-paper-20261117-s04-certificatepeak-final-09';assert driver.count(oldFolder)==1
        (HERE/'evidence/whole_space_diagnostic_driver_v1.py').write_bytes(driver.replace(oldFolder,b'codex-bfs-paper-20261117-s04-certificatespace-final-06'))
        ops=(HERE/'certificate_space_diagnostics.py').read_bytes().replace(b'certificate_space_prepare',b'whole_space_prepare')
        ops=ops.replace(b'certificatespace_',b'wholespace_').replace(b's04-certificatespace-',b's04-wholespace-').replace(b'certificate_space_diagnostic_driver_v1.py',b'whole_space_diagnostic_driver_v1.py')
        (HERE/'whole_space_diagnostics.py').write_bytes(ops)
        check_target();print(json.dumps(dict(frozen=True,complete_final_header_preserved=True,partial_acceptance_allowed=False,target_sha256=sha(target.read_bytes()))));return
    n=int(mode);validate(n);check_target()
    accepted=json.loads((HERE/'CERTIFICATE_SPACE_ACCEPTED.json').read_bytes());prior=json.loads((ROOT/accepted['sources_path']).read_bytes())
    assert sha((ROOT/accepted['sources_path']).read_bytes())==accepted['sources_sha256']
    new={p.stem for p in HERE.glob('PaperWholeSpace*.lean')};sources={};names={};order=[]
    def visit(m):
        if m=='Std' or m in sources:return
        p=HERE/(m+'.lean') if m in new else HERE/prior['sources'][m]['path'];data=p.read_bytes();digest=sha(data)
        assert data.startswith(b'module\n') and b'@[expose] public section' in data and len(data.splitlines())<=10000
        if m not in new:assert digest==prior['sources'][m]['sha256']
        txt=data.decode();assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|implemented_by|extern)\b',txt)
        for dep in re.findall(r'^public import (\w+)\s*$',txt,re.M):visit(dep)
        ns=re.findall(r'^namespace ([\w.]+)',txt,re.M);assert len(ns)==1
        names[m]=[ns[0]+'.'+t for t in re.findall(r'^theorem (\w+)',txt,re.M)];sources[m]=dict(path=p.relative_to(HERE).as_posix(),sha256=digest);order.append(m)
    roots=sys.argv[2:] or ['PaperWholeSpaceOwnedRead']
    for root in roots:assert root in new;visit(root)
    launch=json.loads((HERE/'evidence/certificatespacefinal_06/launch.json').read_bytes())
    manifest=dict(schema_version=1,toolchain='leanprover/lean4:v4.35.0-rc3',dependency_order=order,sources=sources,theorem_names=names,roots=roots,source_pairs={},
      task='Supporting modules of the SINGLE whole-call D4 exit; diagnostic only, no partial acceptance.',full_expected_runtime_proved=False,whole_paper_verified=False,
      reuse_fresh_dependencies=dict(folder=launch['folder'],input_sha256=launch['input_sha256'],result_sha256=accepted['result_sha256']))
    out=HERE/f'evidence/wholespace_{n:02d}';out.mkdir(exist_ok=False);write(out/'sources.json',manifest)
    write(out/'draft_targets.json',dict(status='diagnostic_only_no_partial_acceptance',target_sha256=sha((HERE/'WHOLE_SPACE_TARGETS.json').read_bytes()),
      declarations={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in new if m in sources}))
    with zipfile.ZipFile(out/'sources.zip','w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        for m,item in sources.items():z.writestr('source/'+m+'.lean',(HERE/item['path']).read_bytes())
    print(json.dumps(dict(attempt=n,modules=len(order),new_theorems=sum(len(names[m]) for m in new if m in names),roots=roots,acceptance_credit=False)))
if __name__=='__main__':main()
