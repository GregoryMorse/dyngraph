"""Record accepted D4 raw-history domains without closing initializer/space."""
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
    accepted=verify_accepted_record(HERE/'GLOBAL_DOMAIN_ACCEPTED.json')
    assert accepted['global_raw_history_numeric_domains_proved'] and not accepted['complete_D4_proved']
    evidence=dict(path='bfs/formal/paper/GLOBAL_DOMAIN_ACCEPTED.json',sha256=sha((HERE/'GLOBAL_DOMAIN_ACCEPTED.json').read_bytes()))
    profile=read(HERE/'GLOBAL_DOMAIN_PROFILE.json');sources=read(ROOT/accepted['sources_path'])
    summary=('Globaldomainfinal 09 derives the literal accepted Safe predicate for every finite raw-history prefix from INITIAL counter/record-length magnitudes, finite API input and one input-computable polynomial word margin. Semantic row, position, level, universe and degree bounds and actual registration/inert/active counter growth are proved. The result is inside the same actual-state history correctness and unconditioned retained-seed expectation theorem: Safe and per-prefix numeric margins are no longer inputs. The needed margin is at most 2^31*s^3 for input magnitudes/universe/history length bounded by s>=2; bits=3*k+32 suffices when those are <=2^k, k>=1. The quadratic degree envelope is used only to choose finite words, not to replace the suffix-sensitive expected-cost expression. Fresh canonical exact source/types/allowed-axiom/imported-kernel audit checks 675 modules, 3342 statements and 24 new results. The original draft missed the parity-tag factor on the initial slot magnitude: the preserved arithmetic witness and model repair explicitly change H to 2*H. Algorithms, primitive laws and previous accepted statements are unchanged. Initializer input-domain instantiation and simultaneous mathematical space remain D4; this closes no major obligation or whole-paper claim.')
    remaining=[
        'D4 item 1 exit: instantiate the initial Counters/Lengths and initializer word/dictionary margins from the actual input graph/records/universe and finite history, then substitute the proved global Safe into the initialized expectation theorem. Reconcile label/address conventions and probability/setup/API clauses with the manuscript. No future invariant, visits, cost or space assumption.',
        'D4 items 2-3: derive simultaneous live/detached/scratch/migration mathematical record bounds with reclamation/reuse; reuse justified dictionary/list storage laws. No host allocator/backend gate.',
        'S01.concepts/S02.interfaces: corrected additive component discovery/registry/rebuilding accounting and exact semantic reconciliation; preserve refuted original claims.',
        'S05-S07: corrected ordinary BFS initializer, insertion/deletion/mixed histories, termination, actual corrected time/space and query/output claims.',
        'S08: exact mathematical-claim/model/hypothesis/quantifier reconciliation and fresh whole-required-source/type/axiom/kernel acceptance.'
    ]
    progress=dict(schema_version=1,packet='D4 existing item 1 raw-history domain exit',status='accepted_global_raw_history_domains_initializer_and_space_open',
        attempt=accepted['attempt'],counter_reset=False,maximum_submissions_per_unchanged_approach=6,
        paper_claim_ids=profile['paper_claim_ids'],obligation_ids=profile['obligation_ids'],
        frozen_target=profile['global_domain_contract'],accepted_evidence=evidence,
        modules=accepted['modules'],declarations=accepted['declarations'],new_results=accepted['new_declarations'],
        sources={m:dict(path=(HERE/sources['sources'][m]['path']).relative_to(ROOT).as_posix(),sha256=sources['sources'][m]['sha256'],
            physical_lines=len((HERE/sources['sources'][m]['path']).read_bytes().splitlines())) for m in profile['new_modules']},
        global_raw_history_numeric_domains_proved=True,polynomial_word_width_proved=True,
        initialized_input_domain_instantiation_proved=False,simultaneous_model_space_proved=False,complete_D4_proved=False,
        full_expected_runtime_proved=False,whole_paper_verified=False,major_obligations_completed=3,major_obligations_total=17,whole_claim_closures=7,
        summary=summary,remaining=remaining)
    write(HERE/'GLOBAL_DOMAIN_PROGRESS.json',progress)
    (HERE/'GLOBAL_DOMAIN_PROGRESS.md').write_text('# D4 global raw-history numeric domains\n\n'+summary+'\n\n'+
        'Acceptance: [GLOBAL_DOMAIN_ACCEPTED.json](GLOBAL_DOMAIN_ACCEPTED.json). [Exact sources and next obligations](GLOBAL_DOMAIN_PROGRESS.json).\n\n'+
        '**3/17 major obligations and seven whole-claim closures remain the counts.**\n\n'+
        'Next work, in order:\n\n'+''.join(f'{i}. {text}\n' for i,text in enumerate(remaining,1)),encoding='utf8',newline='\n')
    path=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(path)
    protected={k:deepcopy(ledger[k]) for k in ['counts','rounds','delivery_obligations','paper_claims','major_obligation_closures','supporting_component_pin']}
    component=dict(card=profile['card'],task=accepted['task'],accepted_evidence=evidence,
        modules=accepted['modules'],declarations=accepted['declarations'],new_declarations=accepted['new_declarations'],
        paper_claim_ids=profile['paper_claim_ids'],obligation_ids=profile['obligation_ids'],
        global_raw_history_numeric_domains_proved=True,polynomial_word_width_proved=True,
        initialized_input_domain_instantiation_proved=False,simultaneous_model_space_proved=False,complete_D4_proved=False,
        full_expected_runtime_proved=False,whole_paper_verified=False,remaining=accepted['remaining'])
    prior=[x for x in ledger['additional_mathematical_components'] if x.get('card')==profile['card']]
    assert not prior or prior==[component]
    if not prior:ledger['additional_mathematical_components'].append(component)
    update=dict(updated_date='2026-11-17',status=progress['status'],component_scope=summary,latest_component_evidence=evidence,missing=remaining,whole_paper_verified=False)
    ledger['current_mathematical_progress'].update(update)
    for target,key in [(path,'active_mathematical_packets'),(ROOT/'bfs/PAPER_TASK_BOUNDARY.json','dynamic_packets')]:
        value=ledger if target==path else read(target)
        d4=next(x for x in value[key] if x['id']=='D4')
        d4.update(status='raw_history_domains_accepted_initializer_and_space_open',raw_history_global_domain_evidence=evidence,
            global_raw_history_numeric_domains_proved=True,polynomial_word_width_proved=True,
            initialized_input_domain_instantiation_proved=False,simultaneous_model_space_proved=False,
            checked_raw_history_global_domains=summary,remaining_proof=remaining[0]+' '+remaining[1])
        if target!=path:write(target,value)
    assert all(ledger[k]==v for k,v in protected.items()) and ledger['counts']['completed_major_mathematical_obligations']==3
    write(path,ledger,ascii=False)
    current=read(HERE/'PROGRESS.json');current.update(update)
    (HERE/'PROGRESS.json').write_bytes((json.dumps(current,indent=2)+'\n').replace('\n','\r\n').encode())
    print(json.dumps(dict(evidence=evidence,global_raw_history_domains=True,initializer_domain_instantiation=False,simultaneous_space=False,major_obligations='3/17',whole_paper_verified=False)))

if __name__=='__main__':main()
