"""Accept exactly D3 time/S04.expectation and five time clauses, preserving space exits."""
from pathlib import Path
from copy import deepcopy
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from math_round import verify_accepted_record
sha=lambda d:hashlib.sha256(d).hexdigest()
def read(p):return json.loads(p.read_bytes())
def write(p,v,ascii=True):p.write_bytes((json.dumps(v,indent=2,ensure_ascii=ascii)+'\n').encode())
def pin(p):return dict(path=p.relative_to(ROOT).as_posix(),sha256=sha(p.read_bytes()))

def main():
    require_memory_budget(history=False)
    accepted=verify_accepted_record(HERE/'TIME_CLAUSES_ACCEPTED.json')
    assert accepted['full_expected_runtime_proved'] and accepted['lexbfs_paper_time_clauses_proved']
    assert not accepted['simultaneous_model_space_proved'] and not accepted['whole_paper_verified']
    raw=read(ROOT/accepted['result_path']);manifest=read(ROOT/accepted['sources_path'])
    assert accepted['modules']==685 and accepted['declarations']==3374 and accepted['new_declarations']==21
    manuscript=read(HERE/'TIME_CLAUSES_MANUSCRIPT.json')
    assert sha((ROOT/manuscript['original_path']).read_bytes())==manuscript['current_sha256']
    assert manuscript['accepted_time_clause_evidence_sha256']==sha((HERE/'TIME_CLAUSES_ACCEPTED.json').read_bytes())
    assert manuscript['canonical_abstract_and_verification_sentence_identical']
    evidence=pin(HERE/'TIME_CLAUSES_ACCEPTED.json');mapping=pin(HERE/'TIME_CLAUSES_MODEL.md')
    primary='DynamicLexBFS.PaperTimeClausesMean.initialized_correct_mean'
    clauses={
      'LEX:complexity:active':('Expected O(s+edited incoming/outgoing degree mass) for the SAME actual non-inert raw API call, including endpoint registration; active suffix positivity is derived.',
        ['PaperTimeClausesBounds.active_positive','PaperTimeClausesBounds.step_bound','PaperTimeClausesHistory.calls']),
      'LEX:complexity:inert':('Expected O(1) for the SAME actual inert raw API call including registration, guard and graph edits, without assuming a reachable tail or defined active cutoff.',
        ['PaperTimeClausesBounds.step_bound','PaperTimeClausesHistory.calls']),
      'LEX:complexity:blocks':('Actual raw-history registration blocks, including duplicates and paid loop control, have expected O(k) for k>0 and O(1) empty-block setup; the complete initialized theorem derives the per-call premise on the same states.',
        ['PaperTimeClausesHistory.registration_total','PaperTimeClausesHistory.run_mean','PaperTimeClausesHistory.registration_mean']),
      'LEX:complexity:global':('Every actual update has expected O(n+m) using the edited graph/enlarged universe. Initialization is O(n_initial+m_initial), and the complete initialized finite-history expectation uses the sum of actual branch-exact measures.',
        ['PaperTimeClausesDegrees.row_masses','PaperTimeClausesDegrees.arcs_swap','PaperTimeClausesDegrees.volume_global','PaperTimeClausesDegrees.initial_volume','PaperTimeClausesBounds.global_bound']),
      'LEX:complexity:probability':('The SAME initialized execution retains one uniformly sampled affine seed; actual dictionary collision/load/resizing laws and input-derived finite domains justify every unconditional per-call and history mean for fixed hash-independent inputs.',
        ['PaperRawHistoryMean.initialized_correct_mean','PaperRawEntryMean.correct_mean','PaperTimeClausesHistory.calls','PaperTimeClausesHistory.run_mean'])}
    registry_path=HERE/'claim_closures.json';registry=read(registry_path);old_claims=deepcopy(registry['claims'])
    assert len(old_claims)==7 and not any(c['id'] in clauses for c in old_claims)
    closures=[]
    for claim,(conclusion,supports) in clauses.items():
        supports=['DynamicLexBFS.'+t for t in supports]
        assert set([primary,*supports])<=set(raw['theorem_names'])
        closure=dict(id=claim,theorem=primary,supporting_theorems=supports,
            source='bfs/formal/paper/PaperTimeClausesMean.lean',source_sha256=manifest['sources']['PaperTimeClausesMean']['sha256'],
            conclusion=conclusion,
            model='Corrected initialized LexBFS pseudocode on the explicit word-RAM/indexed-list/dictionary model. Initial graph/row ADT representations, word-sized labels and a finite fixed hash-independent action sequence are inputs. Numeric margins, actual states, invariants, visits and unconditional retained-seed means are derived; no future cost/space contract.',
            type_log=str(Path(accepted['result_path']).with_name('PaperTypes.log')).replace('\\','/'),type_log_sha256=raw['type_log_sha256'],
            kernel_result=accepted['result_path'],kernel_result_sha256=accepted['result_sha256'],
            accepted_evidence=evidence,model_mapping=mapping,
            exclusions=['Simultaneous certificate/model workspace space','Whole LEX:thm:complexity including its space clause','Ordinary BFS S05-S07','Adaptive inputs observing hashes or prior costs','Python/interpreter/ABI/compiler/concrete runtime allocation'])
        registry['claims'].append(closure);closures.append(closure)
    assert registry['claims'][:7]==old_claims
    ledger_path=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(ledger_path)
    assert ledger['counts']['completed_major_mathematical_obligations']==3 and ledger['counts']['newly_proved_claims']==7
    required=next(t for t in ledger['delivery_obligations'] if t['id']=='S04.expectation')
    major=dict(id=required['id'],required_conclusion=required['required_conclusion'],paper_claim_ids=required['paper_claim_ids'],
        component_evidence=evidence,theorems=[primary,'DynamicLexBFS.PaperTimeClausesHistory.calls',
          'DynamicLexBFS.PaperTimeClausesHistory.run_mean','DynamicLexBFS.PaperTimeClausesHistory.registration_mean',
          'DynamicLexBFS.PaperTimeClausesDegrees.initial_volume','DynamicLexBFS.PaperTimeClausesBounds.global_bound'],
        model_mapping=mapping,inherited_final_model_mapping=pin(HERE/'HISTORY_MATH_MODEL.md'),
        scope='All corrected LexBFS expected-time clauses on the SAME initialized finite execution, with explicit retained-seed/fixed-input/unconditional quantifiers and derived numeric legality. Exact pseudocode phasing is corrected privately. Simultaneous space and the entire complexity theorem remain open.',
        closes_full_paper_claim=False)
    assert set(major['theorems'])<=set(raw['theorem_names'])
    obligations_path=HERE/'OBLIGATION_CLOSURES.json';obligations=read(obligations_path)
    assert obligations['closures']==ledger['major_obligation_closures'] and len(obligations['closures'])==3
    obligations['closures'].append(major);ledger['major_obligation_closures'].append(major)
    ledger['counts']['completed_major_mathematical_obligations']=4;ledger['counts']['newly_proved_claims']=12
    for task in [*ledger['delivery_obligations'],*[t for r in ledger['rounds'] for t in r['obligations']]]:
        if task['id']=='S04.expectation':task.update(status='proved_mathematical_obligation_exit',obligation_closure_evidence=major)
    next(r for r in ledger['rounds'] if r['id']=='S04')['status']='in_progress_checked_obligation_exits_with_remaining_open_work'
    for row in ledger['paper_claims']:
        if row['id'] in clauses:
            row.update(mathematical_claim_complete=True,paper_scope_status='proved_by_current_mathematical_development',
                mathematical_closure_evidence=[next(c for c in closures if c['id']==row['id'])])
    assert not next(c for c in ledger['paper_claims'] if c['id']=='LEX:thm:complexity')['mathematical_claim_complete']
    assert not next(c for c in ledger['paper_claims'] if c['id']=='LEX:complexity:certificate_space')['mathematical_claim_complete']
    summary=('Timeclausesfinal 08 completes D3 deliverable 4 and S04.expectation. The SAME actual initialized finite history retains all accepted correctness/output/invariant/per-call/history conclusions and derives literal active suffix, inert constant, nonempty registration-block O(k), edited n+m and initialized-history mean bounds. Active-suffix positivity, preservation of old positions and incoming/outgoing degree double-counting are proved. Finite words are input-derived; one affine seed is retained and every expectation is unconditional for fixed hash-independent inputs. Fresh canonical exact source/types/allowed-axiom/imported-kernel replay checks 685 modules, 3374 statements and 21 new results. The pre-helper complete target header and model bytes are unchanged. The manuscript now describes the deferred tree/level pass and paid sparse reset; both canonical verification paragraphs enumerate the accepted time result and retain the simultaneous-space/Python/whole-paper exclusions. No runtime implementation, primitive law or benchmark changed. Five literal time/probability clauses close; LEX:thm:complexity still includes the open space clause.')
    remaining=[
      'D4 items 2-3 / S04.space plus ownership/reclamation part of S03.maintenance and final space measure in S01.model: prove the exact certificate/model-record space claim at all specified times, deriving live/detached/transient ownership and required standard dictionary/list space. Use D4_SPACE_TARGET.md; no new field/backend encoding or host-allocation proof.',
      'S01.concepts/S02.interfaces: exact semantic reconciliation and corrected additive component discovery/registry/rebuilding accounting; retain refuted original claims.',
      'S05-S07: corrected ordinary BFS initialization, insertion/deletion/mixed histories, invariants/termination, actual corrected time/space and query/output bounds.',
      'S08: exact claim/model/hypothesis/quantifier reconciliation and fresh whole-required-source/type/axiom/kernel acceptance. No whole-paper claim before all exits are verified.']
    update=dict(updated_date='2026-11-17',status='lexbfs_time_complete_simultaneous_space_components_and_ordinary_BFS_open',component_scope=summary,
        latest_component_evidence=evidence,latest_component_closes_paper_clause_ids=list(clauses),missing=remaining,whole_paper_verified=False)
    ledger['current_mathematical_progress'].update(update)
    component=dict(card=accepted['card'],task=accepted['task'],accepted_evidence=evidence,modules=685,declarations=3374,new_declarations=21,
        paper_claim_ids=accepted['paper_claim_ids'],obligation_ids=accepted['obligation_ids'],lexbfs_expected_time_proved=True,
        closed_paper_clause_ids=list(clauses),closed_major_obligation_ids=['S04.expectation'],simultaneous_model_space_proved=False,whole_paper_verified=False,remaining=accepted['remaining'])
    assert not any(c.get('card')==accepted['card'] for c in ledger['additional_mathematical_components'])
    ledger['additional_mathematical_components'].append(component)
    boundary_path=ROOT/'bfs/PAPER_TASK_BOUNDARY.json';boundary=read(boundary_path)
    for value,key in [(ledger,'active_mathematical_packets'),(boundary,'dynamic_packets')]:
        packets={p['id']:p for p in value[key]}
        packets['D1']['remaining_proof']='No D1 exit remains; reuse the accepted same-result operation trace and suffix/degree volume.'
        packets['D2']['remaining_proof']='No D2 time exit remains; the same active caller is instantiated through initialized finite histories with derived numeric legality.'
        packets['D3'].update(status='complete_initialized_literal_time_clauses',complete_D3_proved=True,time_clause_evidence=evidence,
            remaining_proof='No D3 exit remains. All literal active/inert/registration/global time clauses and fixed-input/unconditional retained-seed quantifiers are composed; D4 space remains separate.',checked_literal_time_clauses=summary)
        packets['D4']['remaining_proof']=remaining[0]
    progress=dict(schema_version=1,packet='D3 deliverable 4 completed',status=update['status'],accepted_evidence=evidence,
        modules=685,declarations=3374,new_results=21,attempt=8,counter_reset=False,strategy_review=pin(HERE/'TIME_CLAUSES_STRATEGY_REVIEW.json'),
        frozen_target=pin(HERE/'TIME_CLAUSES_TARGETS.json'),model_mapping=mapping,exit_review=pin(HERE/'TIME_CLAUSES_EXIT_REVIEW.md'),
        paper_time_clause_ids=list(clauses),major_obligation_closed='S04.expectation',major_obligations_completed=4,major_obligations_total=17,
        registered_mathematical_claim_closures=12,simultaneous_model_space_proved=False,whole_paper_verified=False,summary=summary,remaining=remaining)
    # Commit all index changes only after every proof/hash/claim check above passes.
    write(registry_path,registry);write(obligations_path,obligations);write(boundary_path,boundary);write(ledger_path,ledger,ascii=False)
    write(HERE/'TIME_CLAUSES_PROGRESS.json',progress)
    (HERE/'TIME_CLAUSES_PROGRESS.md').write_text('# D3 time and S04.expectation completed\n\n'+summary+'\n\n'+
      '**4/17 major obligations complete; 12 registered mathematical claims/clauses closed.** Simultaneous space and whole-paper verification remain open.\n\n'+
      'Evidence: [accepted proof](TIME_CLAUSES_ACCEPTED.json), [exact target](TIME_CLAUSES_TARGETS.json), [model](TIME_CLAUSES_MODEL.md), [claim mapping](TIME_CLAUSES_EXIT_REVIEW.md).\n\nNext work:\n\n'+
      ''.join(f'{i}. {text}\n' for i,text in enumerate(remaining,1)),encoding='utf8',newline='\n')
    current=read(HERE/'PROGRESS.json');current.update(update)
    (HERE/'PROGRESS.json').write_bytes((json.dumps(current,indent=2)+'\n').replace('\n','\r\n').encode())
    print(json.dumps(dict(accepted_evidence=evidence,closed_major='S04.expectation',closed_paper_clauses=list(clauses),major_obligations='4/17',simultaneous_space=False,whole_paper_verified=False)))
if __name__=='__main__':main()
