"""Credit the exact resident/support and dictionary space dependency only."""
from pathlib import Path
from copy import deepcopy
import hashlib,json,sys
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from evidence_storage import activate_history
from math_round import verify_accepted_record
sha=lambda d:hashlib.sha256(d).hexdigest()
def read(p):return json.loads(p.read_bytes())
def write(p,v):p.write_bytes((json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode())
def pin(p):return dict(path=p.relative_to(ROOT).as_posix(),sha256=sha(p.read_bytes()))
def main():
    require_memory_budget(history=False)
    history=activate_history()
    try:accepted=verify_accepted_record(HERE/'CERTIFICATE_SPACE_ACCEPTED.json')
    finally:history.close()
    assert accepted['resident_certificate_word_layout_proved'] and accepted['actual_member_and_index_support_proved']
    assert accepted['dictionary_resident_and_split_merge_space_proved'] and accepted['initialized_resident_boundaries_proved']
    assert not accepted['simultaneous_model_space_proved'] and not accepted['whole_paper_verified']
    assert accepted['modules']==701 and accepted['declarations']==3436 and accepted['new_declarations']==21
    evidence=pin(HERE/'CERTIFICATE_SPACE_ACCEPTED.json');mapping=pin(HERE/'CERTIFICATE_SPACE_MODEL.md')
    summary=('Certificatespacefinal 06 derives actual owner/done/cell-map support, complete registered leaf payloads and a resident standard certificate word-layout envelope at most 64 graphSize + 128 at every state of the SAME initialized history. '
      'All accepted correctness/time/node-peak conclusions remain. The existing resizing dictionary has exact total bucket occupancy and at most 5 keys + 5 resident words; actual recursive split/merge observations including old storage, migration heads, algorithm frames and partial outputs are at most 16 keys + 32, for every hash seed. '
      'Fresh exact source/type/allowed-axiom/imported-kernel checks cover 701 modules / 3436 statements / 21 new results. Model bytes and all five complete target headers are unchanged. '
      'This completes resident map/payload/layout counts and dictionary resident/split/merge space dependencies only. Whole-call ownership, all temporary lifetimes and full phase composition are open; 4/17 major exits and 12 registered claim/clause closures remain unchanged.')
    remaining=[
      'D4 / S04.space: realize and preserve the selected resident ADT ownership through actual whole-call phases, including release of retired cell/header ownership. Do not count inactive total-function values as erased records or require a new concrete backend.',
      'Derive reconstruction/fringe/group/memo/walk/drained/held/seeded/reset buffer lifetimes and peak occupied counts, and initialization/registration/normalization/all-entry overlap. Compose dictionary request/repair storage where used.',
      'Compose those SAME-call peaks with accepted node-heap and resident bounds to prove the complete O(n+m) certificate space at all stated times, then close exactly the discharged S04.space/S03.maintenance/S01.model exits.',
      'Corrected component/interface accounting; ordinary BFS S05-S07; S08 whole-claim reconciliation and fresh whole-required-source/kernel/publication checks.'
    ]
    update=dict(status='accepted_resident_member_map_and_dictionary_space_dependency',summary=summary,evidence=evidence,model_mapping=mapping,
      paper_claim_ids=accepted['paper_claim_ids'],obligation_ids=accepted['obligation_ids'],
      resident_certificate_word_layout_proved=True,actual_member_and_index_support_proved=True,
      dictionary_resident_and_split_merge_space_proved=True,initialized_resident_boundaries_proved=True,
      all_accepted_conclusions_preserved=True,complete_D4_proved=False,simultaneous_model_space_proved=False,
      whole_paper_verified=False,new_major_obligations=0,new_major_closures=0,new_claim_closures=0,remaining=remaining)
    path=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(path)
    counts=deepcopy(ledger['counts']);closures=deepcopy(ledger['major_obligation_closures'])
    assert counts['completed_major_mathematical_obligations']==4 and len(read(HERE/'claim_closures.json')['claims'])==12
    for task in [*ledger['delivery_obligations'],*[t for r in ledger['rounds'] for t in r['obligations']]]:
        if task['id'] in accepted['obligation_ids']:
            task['certificate_resident_space_dependency']=update
            if task['id']=='S04.space':task['status']='in_progress_resident_and_node_space_checked_whole_call_lifetimes_open'
    ledger['current_mathematical_progress']['certificate_resident_space_dependency']=update
    ledger['current_mathematical_progress']['latest_component_evidence']=evidence
    ledger['certificate_resident_space_progress']=update
    assert ledger['counts']==counts and ledger['major_obligation_closures']==closures
    for claim in ['LEX:lem:size','LEX:thm:complexity','LEX:complexity:certificate_space']:
        row=next(c for c in ledger['paper_claims'] if c['id']==claim);assert not row['mathematical_claim_complete']
        row['certificate_resident_space_dependency']=dict(evidence=evidence,full_claim_closed=False)
    boundaryPath=ROOT/'bfs/PAPER_TASK_BOUNDARY.json';boundary=read(boundaryPath)
    packet=next(p for p in boundary['dynamic_packets'] if p['id']=='D4')
    packet.update(status='finite_words_node_peak_and_resident_counts_complete_whole_call_space_open',
      certificate_resident_space_evidence=evidence,checked_certificate_resident_space=update,remaining_proof=remaining[:3])
    progress=read(HERE/'PROGRESS.json');progress['certificate_resident_space_dependency']=update
    write(path,ledger);write(boundaryPath,boundary);write(HERE/'PROGRESS.json',progress);write(HERE/'CERTIFICATE_SPACE_PROGRESS.json',update)
    (HERE/'CERTIFICATE_SPACE_PROGRESS.md').write_text('# D4 resident and dictionary storage dependency completed\n\n'+summary+'\n\n'+
      'Evidence: [accepted proof](CERTIFICATE_SPACE_ACCEPTED.json), [exact target](CERTIFICATE_SPACE_TARGETS.json), [model and limits](CERTIFICATE_SPACE_MODEL.md).\n\nNext exact exits:\n\n'+
      ''.join(f'{i}. {text}\n' for i,text in enumerate(remaining,1)),encoding='utf8',newline='\n')
    queue=ROOT/'bfs/PROOF_ROUND_QUEUE.md';text=queue.read_text(encoding='utf8')
    old='| D4 | Item 1 complete; item 2 node-heap ownership and actual cut/correct/resume/initializer peak complete; full member/map/scratch word space open | [Certificatepeakfinal 09](formal/paper/CERTIFICATE_PEAK_ACCEPTED.json), [exact remaining space exit](formal/paper/D4_SPACE_TARGET.md) |'
    new='| D4 | Finite words, node peaks, resident member/map support and dictionary resident/split/merge space complete; whole-call ownership and temporary lifetime composition open | [Certificatespacefinal 06](formal/paper/CERTIFICATE_SPACE_ACCEPTED.json), [exact remaining space exit](formal/paper/D4_SPACE_TARGET.md) |'
    assert old in text;queue.write_text(text.replace(old,new),encoding='utf8',newline='\n')
    target=HERE/'D4_SPACE_TARGET.md';text=target.read_text(encoding='utf8')
    old='| 2, member/maps | Derive simultaneous leaf-member and occupied-index record counts; include retained/detached entries that the chosen ADT actually owns | Open |'
    new='| 2, member/maps | Actual owner/done/cell-map support, leaf payloads and resident layout at every initialized-history boundary | Complete at boundaries; whole-call ownership/lifetimes remain open |'
    assert old in text;text=text.replace(old,new)
    old='| 4-5, composition | Justified occupied-key list/dictionary storage with migration overlap; compose the total model-word space with the accepted time theorem | Open |'
    new='| 4-5, composition | Existing dictionary resident occupancy and split/merge frame/output/migration storage are proved; compose all caller lifetimes and request/repair storage with the accepted time theorem | Dictionary laws complete; whole-call composition open |'
    assert old in text;text=text.replace(old,new)
    text+='\nResident/layout and dictionary law evidence: [Certificatespacefinal 06](CERTIFICATE_SPACE_ACCEPTED.json). The [model](CERTIFICATE_SPACE_MODEL.md) identifies the exact standard layout and remaining operational ownership obligations. The next acceptance must be the [whole-call space exit](CERTIFICATE_SPACE_FINAL_EXIT.md), rather than another resident-only or dictionary-only packet.\n'
    target.write_text(text,encoding='utf8',newline='\n')
    print(json.dumps(dict(accepted=evidence,major_obligations='4/17',registered_claims=12,full_space=False,whole_paper_verified=False)))
if __name__=='__main__':main()
