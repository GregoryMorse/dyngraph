"""Reconcile the accepted D3 one-step result with existing claim ledgers.

No proof job, new mathematical obligation, full-claim closure or publication
readiness is created. Input receipts, target text and source bytes are checked.
"""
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
    receipt_path=HERE/'RAW_ENTRY_ACCEPTED.json'
    accepted=verify_accepted_record(receipt_path)
    assert accepted['complete_raw_API_one_step_proved'] and not accepted['complete_D3_proved']
    evidence=dict(path=receipt_path.relative_to(ROOT).as_posix(),sha256=sha(receipt_path.read_bytes()))
    target_path=HERE/'RAW_ENTRY_TARGETS.json'
    profile=read(HERE/'RAW_ENTRY_PROFILE.json')
    sources=read(ROOT/accepted['sources_path'])
    remaining=[
      'D3 deliverable 3: connect the accepted complete initializer and raw API theorem through actual returned states along finite API histories; derive logical-control independence, initialized/history sums and exact unconditioned/conditional/adversary quantifiers.',
      'D3 deliverable 4 and D4: reconcile all time clauses, derive global finite label/timestamp/handle/address/capacity domains and simultaneous mathematical live/detached/scratch/migration space with justified reclamation/reuse.',
      'S01.concepts/S02.interfaces: exact semantic reconciliation and corrected additive component discovery/registry/rebuilding accounting; preserved refuted originals remain refuted.',
      'S05-S07: corrected ordinary BFS pseudocode, initialized/mixed invariants, termination, actual corrected accounting, storage and query/output claims.',
      'S08: literal-claim/model/hypothesis/quantifier reconciliation and fresh whole-required-source/type/axiom/kernel acceptance.'
    ]
    summary=('Rawentryfinal 14 proves the SAME complete raw API call, including explicit and automatic endpoint registration, actual arc/position replies, inert graph edits and cached active updates. OLD maintained state and numeric entry margins derive the exact existing source result, next-call invariant, common returned records/cursors, record/tree/position growth and retained-seed expected cost. No future invariant, supplied future table family, scan/visit budget, total cost or termination is assumed. Fresh canonical source/exact-type/allowed-axiom/imported-kernel replay covers 662 modules, 3308 statements and 24 new results. The pre-helper complete target header and program tokens are preserved; the exact original layout and local binder repairs retain failed bytes/logs. Initialized histories and global domains/simultaneous model space remain open. No Python/backend/host-allocation gate is added.')
    progress=dict(schema_version=1,packet='D3 existing deliverable 2',status='complete_raw_API_one_step_source_type_axiom_imported_kernel_accepted',
      attempt=accepted['attempt'],counter_reset=False,maximum_submissions_per_unchanged_approach=6,
      paper_claim_ids=profile['paper_claim_ids'],obligation_ids=profile['obligation_ids'],
      frozen_complete_target=dict(path=target_path.relative_to(ROOT).as_posix(),sha256=sha(target_path.read_bytes())),
      accepted_evidence=evidence,modules=accepted['modules'],declarations=accepted['declarations'],new_theorems=accepted['new_declarations'],
      sources={n:dict(path=(HERE/sources['sources'][n]['path']).relative_to(ROOT).as_posix(),
          sha256=sources['sources'][n]['sha256'],physical_lines=len((HERE/sources['sources'][n]['path']).read_bytes().splitlines())) for n in profile['new_modules']},
      complete_D3=False,complete_initialized_history=False,full_expected_runtime_proved=False,whole_paper_verified=False,
      major_obligations_completed=3,major_obligations_total=17,whole_claim_closures=7,
      model='Existing justified word-RAM/ADT/dictionary laws; no new primitive encoding or backend gate.',
      probability='Finite uniform unconditioned retained-seed mean for common logical inputs/records. No conditional latency or hash-adaptive edit policy is inferred.',
      summary=summary,remaining=remaining)
    write(HERE/'RAW_ENTRY_PROGRESS.json',progress)
    (HERE/'RAW_ENTRY_PROGRESS.md').write_text('# D3 raw API one-step exit\n\n'+summary+'\n\n'+
      'Acceptance: [RAW_ENTRY_ACCEPTED.json](RAW_ENTRY_ACCEPTED.json). Exact source/target/attempt pins: [RAW_ENTRY_PROGRESS.json](RAW_ENTRY_PROGRESS.json). '+
      'Model and original syntax repairs: [RAW_ENTRY_MODEL.md](RAW_ENTRY_MODEL.md).\n\n'+
      '**3/17 major obligations and seven whole-claim closures remain the current counts.** This result closes existing D3 deliverable 2, not the complete D3/history or expected-runtime/space claim.\n\n'+
      'Next work, in order:\n\n'+''.join(f'{i}. {text}\n' for i,text in enumerate(remaining,1)),encoding='utf8',newline='\n')
    ledger_path=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(ledger_path)
    before={key:deepcopy(ledger[key]) for key in ['counts','rounds','delivery_obligations','paper_claims','major_obligation_closures','supporting_component_pin']}
    component=dict(card='rawentryfinal',task=accepted['task'],accepted_evidence=evidence,
        modules=accepted['modules'],declarations=accepted['declarations'],new_declarations=accepted['new_declarations'],
        paper_claim_ids=profile['paper_claim_ids'],obligation_ids=profile['obligation_ids'],
        complete_raw_API_one_step_proved=True,complete_initialized_history_proved=False,complete_D3_proved=False,
        full_expected_runtime_proved=False,whole_paper_verified=False,remaining=accepted['remaining'])
    existing=[x for x in ledger['additional_mathematical_components'] if x['card']=='rawentryfinal']
    assert not existing or existing==[component]
    if not existing:ledger['additional_mathematical_components'].append(component)
    update=dict(updated_date='2026-11-17',status='raw_API_one_step_accepted_initialized_history_and_global_space_open',
        component_scope=summary,latest_component_evidence=evidence,missing=remaining,whole_paper_verified=False)
    ledger['current_mathematical_progress'].update(update)
    for path,key in [(ledger_path,'active_mathematical_packets'),(ROOT/'bfs/PAPER_TASK_BOUNDARY.json','dynamic_packets')]:
        value=ledger if path==ledger_path else read(path)
        packet=next(x for x in value[key] if x['id']=='D3')
        packet.update(raw_API_one_step_evidence=evidence,raw_API_derives_next_call_invariant=True,
            raw_API_has_explicit_old_entry_domains=True,checked_raw_API_one_step=summary,
            remaining_proof=remaining[0]+' '+remaining[1],complete_BFS_request_trace_instantiated=False)
        d2=next(x for x in value[key] if x['id']=='D2')
        d2['remaining_proof']='D2 active expectation, complete initializer, registration blocks, active scratch and complete raw API one-step are accepted under explicit OLD numeric domains. D3 initialized history/quantifier composition and D4 global domains/simultaneous mathematical space remain. Corrected components, ordinary BFS and S08 retain their exits. No backend/host-runtime gate.'
        if path!=ledger_path:write(path,value)
    for key,value in before.items():assert ledger[key]==value,key
    assert ledger['counts']['completed_major_mathematical_obligations']==3 and not ledger['whole_paper_verified']
    write(ledger_path,ledger,ascii=False)
    current=read(HERE/'PROGRESS.json');current.update(update)
    (HERE/'PROGRESS.json').write_bytes((json.dumps(current,indent=2)+'\n').replace('\n','\r\n').encode())
    print(json.dumps(dict(accepted_evidence=evidence,raw_API_one_step=True,initialized_history=False,major_obligations='3/17',whole_claim_closures=7,whole_paper_verified=False)))

if __name__=='__main__':main()
