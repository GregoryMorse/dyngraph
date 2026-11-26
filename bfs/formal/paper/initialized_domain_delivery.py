"""Record accepted initialized finite domains; preserve whole-claim counts."""
from pathlib import Path
from copy import deepcopy
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from math_round import verify_accepted_record
sha=lambda data:hashlib.sha256(data).hexdigest()
def read(path):return json.loads(path.read_bytes())
def write(path,value,ascii=True):path.write_bytes((json.dumps(value,indent=2,ensure_ascii=ascii)+'\n').encode())

def main():
    require_memory_budget(history=False)
    accepted=verify_accepted_record(HERE/'INITIALIZED_DOMAIN_ACCEPTED.json')
    assert accepted['complete_initialized_finite_word_domains_proved'] and not accepted['complete_D4_proved']
    target=read(HERE/'INITIALIZED_DOMAIN_TARGETS.json')
    assert sha((ROOT/target['source']).read_bytes())==target['source_sha256']
    assert sha((ROOT/target['model']).read_bytes())==target['model_sha256']
    paper=read(HERE/'INITIALIZED_DOMAIN_MANUSCRIPT.json')
    assert paper['accepted_initialized_domain_sha256']==sha((HERE/'INITIALIZED_DOMAIN_ACCEPTED.json').read_bytes())
    for key in ['current','preserved_before']:assert sha((ROOT/paper[key]['path']).read_bytes())==paper[key]['sha256']
    evidence=dict(path='bfs/formal/paper/INITIALIZED_DOMAIN_ACCEPTED.json',sha256=sha((HERE/'INITIALIZED_DOMAIN_ACCEPTED.json').read_bytes()))
    profile=read(HERE/'INITIALIZED_DOMAIN_PROFILE.json');sources=read(ROOT/accepted['sources_path'])
    summary=('Initializeddomainfinal 02 completes existing D4 item 1. Actual input adjacency counters and row-record lengths plus initial graph volume bound the complete initializer outputs. Proved search/discovery/cache laws derive source counters and the literal initialFootprint envelope. The initializer own tagged-word and dictionary margins and every raw-history prefix Safe condition follow from one input-computable margin; none is an input to the complete initialized-history theorem. Every accepted source/output/invariant/per-call/history-mean conclusion is preserved verbatim. Initial input word/ADT representations and common fixed finite API inputs remain explicit. A checked width bits=6*k+95 suffices for numeric input magnitudes, initial vertex count and history length bounded by 2^k, k>=1; the existing key-width convention then permits width=12*k+194, with input labels fitting the selected tagged convention. The quadratic degree envelope selects words only; suffix-sensitive cost is retained. Fresh canonical exact source/type/allowed-axiom/imported-kernel audit checks 680 modules, 3353 statements and 11 new results. The pre-helper main source and model bytes are unchanged. No runtime implementation or primitive law changes. The manuscript clarifies combined API ownership, old-status timing, redundant calls and finite-history word width, preserving its prior bytes privately. Literal time-clause/pseudocode correspondence and simultaneous certificate/model space remain; no whole-paper or major closure is inferred.')
    remaining=[
        'D3 deliverable 4 / S03.maintenance / S04.expectation: finish the named paper-pseudocode and time-clause correspondence card. Reconcile deferred tree/position/boundary phases with the manuscript sketch; normalize the SAME source active/inert/registration/history budgets to s, edited degrees and n+m. Reuse accepted state/operation/dictionary laws. API ownership and finite-word convention are now clarified; do not reopen numeric domains or add a backend gate.',
        'D4 items 2-3 / S04.space: prove exactly the stated certificate/model-record bound, including simultaneous detached and transient records and required dictionary/list storage. Use abstract owned-record/handle laws with justified reclamation; do not require Python allocation, ABI banks, stale fields of an unused backend or compiler-generated stacks.',
        'S01.concepts/S02.interfaces: corrected additive component discovery/registry/rebuilding accounting and exact semantic reconciliation; preserve refuted original claims.',
        'S05-S07: corrected ordinary BFS initializer, insertion/deletion/mixed histories, termination, actual corrected time/space and query/output claims.',
        'S08: exact mathematical-claim/model/hypothesis/quantifier reconciliation and fresh whole-required-source/type/axiom/kernel acceptance.'
    ]
    progress=dict(schema_version=1,packet='D4 existing item 1 completed',status='initialized_finite_word_domains_accepted_time_correspondence_and_space_open',
        attempt=accepted['attempt'],counter_reset=False,maximum_submissions_per_unchanged_approach=6,
        paper_claim_ids=profile['paper_claim_ids'],obligation_ids=profile['obligation_ids'],
        frozen_target=profile['initialized_domain_contract'],accepted_evidence=evidence,
        modules=accepted['modules'],declarations=accepted['declarations'],new_results=accepted['new_declarations'],
        sources={m:dict(path=(HERE/sources['sources'][m]['path']).relative_to(ROOT).as_posix(),sha256=sources['sources'][m]['sha256'],
            physical_lines=len((HERE/sources['sources'][m]['path']).read_bytes().splitlines())) for m in profile['new_modules']},
        complete_initialized_finite_word_domains_proved=True,global_numeric_domains_proved=True,polynomial_word_width_proved=True,
        all_accepted_initialized_conclusions_preserved=True,prehelper_main_and_model_source_bytes_preserved=True,
        simultaneous_model_space_proved=False,complete_D4_proved=False,full_expected_runtime_proved=False,whole_paper_verified=False,
        major_obligations_completed=3,major_obligations_total=17,whole_claim_closures=7,summary=summary,remaining=remaining)
    write(HERE/'INITIALIZED_DOMAIN_PROGRESS.json',progress)
    (HERE/'INITIALIZED_DOMAIN_PROGRESS.md').write_text('# D4 initialized finite-word domains completed\n\n'+summary+'\n\n'+
        'Acceptance: [INITIALIZED_DOMAIN_ACCEPTED.json](INITIALIZED_DOMAIN_ACCEPTED.json). [Exact sources and remaining obligations](INITIALIZED_DOMAIN_PROGRESS.json).\n\n'+
        '**3/17 major obligations and seven whole-claim closures remain the counts.** D4 item 1 is complete; D4 mathematical space and the separate paper time-correspondence exit remain.\n\n'+
        'Next work, in order:\n\n'+''.join(f'{i}. {text}\n' for i,text in enumerate(remaining,1)),encoding='utf8',newline='\n')
    path=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(path)
    protected={k:deepcopy(ledger[k]) for k in ['counts','rounds','delivery_obligations','paper_claims','major_obligation_closures','supporting_component_pin']}
    component=dict(card=profile['card'],task=accepted['task'],accepted_evidence=evidence,
        modules=accepted['modules'],declarations=accepted['declarations'],new_declarations=accepted['new_declarations'],
        paper_claim_ids=profile['paper_claim_ids'],obligation_ids=profile['obligation_ids'],
        initialized_input_domain_instantiation_proved=True,global_numeric_domains_proved=True,polynomial_word_width_proved=True,
        simultaneous_model_space_proved=False,complete_D4_proved=False,full_expected_runtime_proved=False,whole_paper_verified=False,
        remaining=accepted['remaining'])
    prior=[x for x in ledger['additional_mathematical_components'] if x.get('card')==profile['card']]
    assert not prior or prior==[component]
    if not prior:ledger['additional_mathematical_components'].append(component)
    update=dict(updated_date='2026-11-17',status=progress['status'],component_scope=summary,latest_component_evidence=evidence,missing=remaining,whole_paper_verified=False)
    ledger['current_mathematical_progress'].update(update)
    for dest,key in [(path,'active_mathematical_packets'),(ROOT/'bfs/PAPER_TASK_BOUNDARY.json','dynamic_packets')]:
        value=ledger if dest==path else read(dest)
        packets={x['id']:x for x in value[key]}
        packets['D1']['remaining_proof']='No D1 exit remains. Accepted actual mathematical operation trace and suffix/degree volume are reused; paper correspondence belongs to D3/S01.model/S04.expectation, simultaneous mathematical space to D4.'
        packets['D2']['remaining_proof']='Complete initialized/all-case/history expectation and finite-word legality are composed from input data under the explicit initial word/ADT convention. Literal paper time/pseudocode correspondence and D4 simultaneous mathematical space remain. No further word/field/backend construction is a gate.'
        packets['D3'].update(initialized_numeric_domain_evidence=evidence,global_numeric_domains_proved=True,
            initialized_input_domain_instantiation_proved=True,complete_D3_proved=False,
            checked_initialized_numeric_domains=summary,remaining_proof=remaining[0])
        packets['D4'].update(status='finite_word_domains_complete_simultaneous_space_open',initialized_numeric_domain_evidence=evidence,
            global_numeric_domains_proved=True,initialized_input_domain_instantiation_proved=True,finite_word_item_1_complete=True,
            simultaneous_model_space_proved=False,checked_initialized_numeric_domains=summary,remaining_proof=remaining[1])
        if dest!=path:write(dest,value)
    assert all(ledger[k]==v for k,v in protected.items()) and ledger['counts']['completed_major_mathematical_obligations']==3
    write(path,ledger,ascii=False)
    current=read(HERE/'PROGRESS.json');current.update(update)
    (HERE/'PROGRESS.json').write_bytes((json.dumps(current,indent=2)+'\n').replace('\n','\r\n').encode())
    print(json.dumps(dict(evidence=evidence,D4_finite_word_item_1_complete=True,simultaneous_space=False,major_obligations='3/17',whole_paper_verified=False)))

if __name__=='__main__':main()
