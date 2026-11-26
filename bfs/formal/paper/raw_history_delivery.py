"""Record the accepted initialized-history result without closing D4 or S08."""
from pathlib import Path
from copy import deepcopy
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from math_round import verify_accepted_record

def sha(data):return hashlib.sha256(data).hexdigest()
def read(path):return json.loads(path.read_bytes())
def write(path,value,ascii=True):path.write_bytes((json.dumps(value,indent=2,ensure_ascii=ascii)+'\n').encode())

def main():
    require_memory_budget(history=False)
    accepted=verify_accepted_record(HERE/'RAW_HISTORY_ACCEPTED.json')
    assert accepted['complete_initialized_history_composition_proved'] and not accepted['global_numeric_domains_proved']
    evidence=dict(path='bfs/formal/paper/RAW_HISTORY_ACCEPTED.json',sha256=sha((HERE/'RAW_HISTORY_ACCEPTED.json').read_bytes()))
    profile=read(HERE/'RAW_HISTORY_PROFILE.json');sources=read(ROOT/accepted['sources_path'])
    summary=('Rawhistoryfinal 10 composes the SAME complete initializer and raw API calls through finite histories on actual returned states. It constructs the existing mathematical Run and derives a common logical representation at every call, every call unconditioned retained-seed mean, the final invariant and summed history mean. Source/record controls are common across seeds; inputs are a common fixed finite graph/API sequence. Safe contains explicit numeric-only word/counter/capacity conditions over source prefixes, not future tables/models, visit counts, termination, total cost or space. Global derivation of those conditions and simultaneous mathematical space remain D4. Fresh canonical source/exact-type/allowed-axiom/imported-kernel replay checks 668 modules, 3318 statements and 10 new results. Runtime program bytes are preserved. The original unelaborated Prop-recursive specification was replaced by a proof-only schedule with both-direction existing-Run connection and checked literal rules; existential separators and strict-linter repairs are disclosed. This is D3 deliverable 3 under finite-domain conditions, not whole-paper or whole expected-runtime/space closure.')
    remaining=[
      'D3 deliverable 4 / S01.model / S04: reconcile initialized, registration, inert, active and history quantifiers with the manuscript; derive global finite label/timestamp/handle/address/capacity conditions (Safe) and simultaneous mathematical live/detached/scratch/migration storage with justified reclamation/reuse. No host allocator/backend gate.',
      'S01.concepts/S02.interfaces: exact semantic reconciliation and corrected additive component discovery/registry/rebuilding accounting; preserve the refuted original claims.',
      'S05-S07: corrected ordinary BFS state/initializer, insertion/deletion/mixed histories, termination, corrected actual accounting, space and query/output claims.',
      'S08: exact literal-claim/model/hypothesis/quantifier reconciliation and fresh whole-required-source/type/axiom/kernel acceptance.'
    ]
    progress=dict(schema_version=1,packet='D3 existing deliverable 3',status='initialized_actual_history_composition_accepted_under_numeric_domains',
        attempt=accepted['attempt'],counter_reset=False,maximum_submissions_per_unchanged_approach=6,
        paper_claim_ids=profile['paper_claim_ids'],obligation_ids=profile['obligation_ids'],
        frozen_target=profile['prehelper_history_contract'],accepted_evidence=evidence,
        modules=accepted['modules'],declarations=accepted['declarations'],new_results=accepted['new_declarations'],
        sources={m:dict(path=(HERE/sources['sources'][m]['path']).relative_to(ROOT).as_posix(),sha256=sources['sources'][m]['sha256'],
            physical_lines=len((HERE/sources['sources'][m]['path']).read_bytes().splitlines())) for m in profile['new_modules']},
        every_actual_call_has_common_representation_and_unconditioned_mean=True,complete_initialized_composition=True,
        global_numeric_domains_proved=False,simultaneous_model_space_proved=False,complete_D3_proved=False,
        full_expected_runtime_proved=False,whole_paper_verified=False,major_obligations_completed=3,major_obligations_total=17,whole_claim_closures=7,
        probability=accepted['probability'],summary=summary,remaining=remaining)
    write(HERE/'RAW_HISTORY_PROGRESS.json',progress)
    (HERE/'RAW_HISTORY_PROGRESS.md').write_text('# D3 initialized-history exit under numeric domains\n\n'+summary+'\n\n'+
        'Acceptance: [RAW_HISTORY_ACCEPTED.json](RAW_HISTORY_ACCEPTED.json). [Exact source/target pins](RAW_HISTORY_PROGRESS.json). '+
        '[Model, probability and disclosed presentation repairs](RAW_HISTORY_MODEL.md).\n\n'+
        '**3/17 major obligations and seven whole-claim closures remain the current counts.** D3 deliverable 3 is now composed under explicit numeric domains. '+
        'D4 must derive global representability and simultaneous mathematical space; this is not whole expected-runtime or whole-paper closure.\n\n'+
        'Next work, in order:\n\n'+''.join(f'{i}. {text}\n' for i,text in enumerate(remaining,1)),encoding='utf8',newline='\n')
    path=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(path)
    before={k:deepcopy(ledger[k]) for k in ['counts','rounds','delivery_obligations','paper_claims','major_obligation_closures','supporting_component_pin']}
    component=dict(card='rawhistoryfinal',task=accepted['task'],accepted_evidence=evidence,modules=668,declarations=3318,new_declarations=10,
        paper_claim_ids=profile['paper_claim_ids'],obligation_ids=profile['obligation_ids'],complete_initialized_history_composition_proved=True,
        global_numeric_domains_proved=False,simultaneous_model_space_proved=False,complete_D3_proved=False,
        full_expected_runtime_proved=False,whole_paper_verified=False,remaining=accepted['remaining'])
    prior=[x for x in ledger['additional_mathematical_components'] if x.get('card')=='rawhistoryfinal'];assert not prior or prior==[component]
    if not prior:ledger['additional_mathematical_components'].append(component)
    update=dict(updated_date='2026-11-17',status='initialized_actual_history_accepted_global_numeric_domains_and_space_open',
        component_scope=summary,latest_component_evidence=evidence,missing=remaining,whole_paper_verified=False)
    ledger['current_mathematical_progress'].update(update)
    for target,key in [(path,'active_mathematical_packets'),(ROOT/'bfs/PAPER_TASK_BOUNDARY.json','dynamic_packets')]:
        value=ledger if target==path else read(target)
        d3=next(x for x in value[key] if x['id']=='D3')
        d3.update(initialized_actual_history_evidence=evidence,every_call_common_representation_and_mean=True,
            complete_BFS_request_trace_instantiated=True,history_instantiation_has_explicit_numeric_domains=True,
            global_numeric_domains_proved=False,simultaneous_model_space_proved=False,checked_initialized_actual_history=summary,remaining_proof=remaining[0])
        d2=next(x for x in value[key] if x['id']=='D2')
        d2['remaining_proof']='Active, initializer, registration, raw API and initialized actual-history expectation are accepted under explicit numeric entry/prefix domains. Derive global finite-word/address/capacity instantiation and simultaneous mathematical space in D4; reconcile manuscript quantifiers. Corrected components, ordinary BFS and S08 retain their exits.'
        if target!=path:write(target,value)
    assert all(ledger[k]==v for k,v in before.items()) and ledger['counts']['completed_major_mathematical_obligations']==3
    write(path,ledger,ascii=False)
    current=read(HERE/'PROGRESS.json');current.update(update)
    (HERE/'PROGRESS.json').write_bytes((json.dumps(current,indent=2)+'\n').replace('\n','\r\n').encode())
    print(json.dumps(dict(evidence=evidence,initialized_composition=True,global_numeric_domains=False,simultaneous_space=False,major_obligations='3/17',whole_paper_verified=False)))

if __name__=='__main__':main()
