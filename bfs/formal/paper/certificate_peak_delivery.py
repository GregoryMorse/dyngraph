"""Credit only the accepted D4 node-heap dependency, never full space."""
from pathlib import Path
import hashlib,json,sys
from copy import deepcopy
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
    try:accepted=verify_accepted_record(HERE/'CERTIFICATE_PEAK_ACCEPTED.json')
    finally:history.close()
    assert accepted['actual_certificate_node_heap_peak_proved'] and accepted['initialized_history_boundary_ownership_proved']
    assert not accepted['simultaneous_model_space_proved'] and not accepted['whole_paper_verified']
    assert accepted['modules']==695 and accepted['declarations']==3415 and accepted['new_declarations']==41
    evidence=pin(HERE/'CERTIFICATE_PEAK_ACCEPTED.json');mapping=pin(HERE/'CERTIFICATE_PEAK_MODEL.md')
    summary=('Certificatepeakfinal 09 proves D4 item 2 certificate node-heap ownership and actual cut/correct/resume peak: '
      'at every observed heap write, old nodes + returned nodes + 2; order update at most 2 graphSize(old) + 2 graphSize(new) + 8; '
      'initializer at most 2 graphSize + 3. The SAME initialized history retains all accepted time/correctness conclusions and derives '
      'every certificate boundary bound. All present nodes, including detached nodes, are counted. No desired space, visit or future '
      'invariant is assumed. Fresh exact source/type/allowed-axiom/imported-kernel replay checks 695 modules / 3415 statements / 41 new results. '
      'This completes a necessary node-heap dependency only: full simultaneous member/map/scratch/dictionary word space and remaining '
      'registration/normalization/entry phase peaks are open. Major counts stay 4/17 and registered whole mathematical claims/clauses stay 12.')
    remaining=[
      'D4 / S04.space: simultaneous leaf-member/map/fringe/mark/walk/reset/temporary record counts and lifetimes; remaining registration, normalization and full entry phase peaks; standard occupied-key dictionary/list storage and migration overlap.',
      'Compose full model-word space with the accepted SAME-execution time theorem; only then close S04.space and the discharged parts of S03.maintenance/S01.model.',
      'Corrected component accounting and semantic reconciliation in S01.concepts/S02.interfaces.',
      'Ordinary BFS S05-S07: corrected state, initialization, insertion/deletion, mixed histories, invariants, termination, time/space and queries.',
      'S08: reconcile every paper claim, model and hypothesis; fresh whole-required-source/type/axiom/kernel acceptance and final publication checks.'
    ]
    update=dict(status='accepted_certificate_node_heap_dependency_full_space_open',summary=summary,evidence=evidence,model_mapping=mapping,
      paper_claim_ids=accepted['paper_claim_ids'],obligation_ids=accepted['obligation_ids'],
      actual_certificate_node_heap_peak_proved=True,initialized_history_boundary_ownership_proved=True,
      all_accepted_time_conclusions_preserved=True,complete_D4_proved=False,simultaneous_model_space_proved=False,
      whole_paper_verified=False,new_major_obligations=0,new_major_closures=0,new_claim_closures=0,remaining=remaining)
    ledgerPath=ROOT/'bfs/COMPLETION_LEDGER.json';ledger=read(ledgerPath)
    beforeCounts=deepcopy(ledger['counts']);beforeClosures=deepcopy(ledger['major_obligation_closures'])
    assert beforeCounts['completed_major_mathematical_obligations']==4
    assert len(read(HERE/'claim_closures.json')['claims'])==12
    for task in [*ledger['delivery_obligations'],*[t for r in ledger['rounds'] for t in r['obligations']]]:
        if task['id'] in accepted['obligation_ids']:
            task['certificate_node_heap_dependency']=update
            if task['id']=='S04.space':task['status']='in_progress_node_heap_peak_checked_full_word_space_open'
    ledger['current_mathematical_progress']['certificate_node_heap_dependency']=update
    ledger['current_mathematical_progress']['latest_component_evidence']=evidence
    ledger['certificate_node_heap_progress']=update
    assert ledger['counts']==beforeCounts and ledger['major_obligation_closures']==beforeClosures
    for claim in ['LEX:thm:complexity','LEX:complexity:certificate_space']:
        row=next(c for c in ledger['paper_claims'] if c['id']==claim);assert not row['mathematical_claim_complete']
        row['certificate_node_heap_dependency']=dict(evidence=evidence,full_claim_closed=False)
    boundaryPath=ROOT/'bfs/PAPER_TASK_BOUNDARY.json';boundary=read(boundaryPath)
    packet=next(p for p in boundary['dynamic_packets'] if p['id']=='D4')
    packet.update(status='finite_words_and_certificate_node_peak_complete_full_word_space_open',
      certificate_node_heap_evidence=evidence,checked_certificate_node_heap=update,remaining_proof=remaining[:2])
    progress=read(HERE/'PROGRESS.json');progress['certificate_node_heap_dependency']=update
    write(ledgerPath,ledger);write(boundaryPath,boundary);write(HERE/'PROGRESS.json',progress)
    write(HERE/'CERTIFICATE_PEAK_PROGRESS.json',update)
    queue=ROOT/'bfs/PROOF_ROUND_QUEUE.md'
    text=queue.read_text(encoding='utf8')
    old='| D4 | Item 1 complete: initializer and all history numeric domains, with explicit logarithmic word choice; simultaneous mathematical space open | [Initializeddomainfinal 02](formal/paper/INITIALIZED_DOMAIN_ACCEPTED.json), next [space exit](formal/paper/D4_SPACE_TARGET.md) |'
    new='| D4 | Item 1 complete; item 2 node-heap ownership and actual cut/correct/resume/initializer peak complete; full member/map/scratch word space open | [Certificatepeakfinal 09](formal/paper/CERTIFICATE_PEAK_ACCEPTED.json), [exact remaining space exit](formal/paper/D4_SPACE_TARGET.md) |'
    assert old in text or new in text
    queue.write_text(text.replace(old,new),encoding='utf8',newline='\n')
    target=HERE/'D4_SPACE_TARGET.md'
    note='''
## Checked progress and next bounded work

[Certificatepeakfinal 09](CERTIFICATE_PEAK_ACCEPTED.json) establishes the
node-heap part of items 2-3: all present/detached records are counted during
the actual cut, boundary correction and resumed recording; initialization
and every initialized-history boundary are bounded. The exact scope and
formulas are in [the model mapping](CERTIFICATE_PEAK_MODEL.md).

The next exit is the remaining **same certificate space measure**:

| Existing item | Required proof | Status |
| --- | --- | --- |
| 1, finite words | Input-derived word widths on initialized histories | Complete, reuse unchanged |
| 2, node ownership | Exact present-node ownership, initializer/update node peak, all history boundaries | Complete for the named phases |
| 2, member/maps | Derive simultaneous leaf-member and occupied-index record counts; include retained/detached entries that the chosen ADT actually owns | Open |
| 3-4, temporary phases | Fringe/group/walk/reset lifetimes and remaining registration, normalization and full entry peaks within the manuscript measure | Open |
| 4-5, composition | Justified occupied-key list/dictionary storage with migration overlap; compose the total model-word space with the accepted time theorem | Open |

Do not restart finite-word or time proofs, create a concrete backend gate,
or treat the node count as total word space. The mathematical completion
ledger remains 4/17 major exits and 12 registered claim/clause closures.
'''
    text=target.read_text(encoding='utf8')
    assert '## Checked progress and next bounded work' not in text
    target.write_text(text+note,encoding='utf8',newline='\n')
    (HERE/'CERTIFICATE_PEAK_PROGRESS.md').write_text('# D4 certificate node-heap dependency completed\n\n'+summary+'\n\n'+
      'Evidence: [accepted proof](CERTIFICATE_PEAK_ACCEPTED.json), [frozen target](CERTIFICATE_PEAK_TARGETS.json), '
      '[model and exact exclusions](CERTIFICATE_PEAK_MODEL.md).\n\nNext exits:\n\n'+
      ''.join(f'{i}. {s}\n' for i,s in enumerate(remaining,1)),encoding='utf8',newline='\n')
    print(json.dumps(dict(accepted=evidence,major_obligations='4/17',registered_claims=12,full_space=False,whole_paper_verified=False)))
if __name__=='__main__':main()
