"""Record and validate the six terminal raw-entry attempts before strategy two.

Does not run Lean, weaken a target or grant acceptance. Subsequent preparation
must still pin every input and respect the six-submission strategy bound.
"""
from pathlib import Path
import hashlib,json,sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
def sha(data):return hashlib.sha256(data).hexdigest()

def raw(path):
    from round_hygiene import raw_read
    return raw_read(path)

def pins(first=1,last=6):
    target=HERE/'RAW_ENTRY_TARGETS.json'
    records=[]
    review_path=HERE/('RAW_ENTRY_STRATEGY_REVIEW.json' if first==1 else 'RAW_ENTRY_FINAL_JOIN_REVIEW.json')
    frozen=json.loads(raw(review_path)) if review_path.is_file() else None
    for attempt in range(first,last+1):
        folder=HERE/'evidence'/f'rawentry_{attempt:02d}'
        launch=json.loads(raw(folder/'launch.json'))
        observed=json.loads(raw(folder/'observation.json'))
        assert observed['unit']['MainPID']=='0' and observed['unit']['ActiveState'] in ('failed','inactive')
        failure=json.loads(raw(folder/'failure.json'))
        assert failure['stage']=='compile' and failure['failed_modules']
        files={}
        paths=[ROOT/p for p in next(r for r in frozen['attempts'] if r['attempt']==attempt)['files']] if frozen else sorted(folder.iterdir())
        for path in paths:
            if path.name in ('sources.json','sources.zip','draft_targets.json','launch.json','diagnostic.json','failure.json','observation.json','progress.json') or path.name.startswith('compile_'):
                files[path.relative_to(ROOT).as_posix()]=sha(raw(path))
        assert files and launch['input_sha256']==files[(folder/'sources.zip').relative_to(ROOT).as_posix()]
        records.append(dict(attempt=attempt,input_sha256=launch['input_sha256'],files=files))
    return dict(target_sha256=sha(target.read_bytes()),attempts=records)

def validate_attempt(attempt):
    assert 1<=attempt<=18
    if attempt>6:
        review=json.loads((HERE/'RAW_ENTRY_STRATEGY_REVIEW.json').read_bytes())
        assert all(review[k]==v for k,v in pins().items())
        assert review['counter_reset'] is False and review['next_strategy_attempts']==list(range(7,13))
    if attempt>12:
        review=json.loads((HERE/'RAW_ENTRY_FINAL_JOIN_REVIEW.json').read_bytes())
        assert all(review[k]==v for k,v in pins(7,12).items())
        assert review['counter_reset'] is False and attempt in review['next_strategy_attempts']==list(range(13,19))
        for name,item in review['compiled_phase_sources'].items():
            assert sha((HERE/(name+'.lean')).read_bytes())==item['sha256']
        from round_hygiene import declarations
        target=json.loads((HERE/'RAW_ENTRY_TARGETS.json').read_bytes())
        current=declarations((ROOT/target['source']).read_bytes())
        assert json.loads(json.dumps(current))==target['targets']

def main():
    if sys.argv[1]=='final-join':
        path=HERE/'RAW_ENTRY_FINAL_JOIN_REVIEW.json'
        assert not path.exists()
        manifest=json.loads((HERE/'evidence/rawentry_12/sources.json').read_bytes())
        progress=json.loads((HERE/'evidence/rawentry_12/progress.json').read_bytes())
        names=['PaperRawEntryProgram','PaperRawEntryModel','PaperRawEntryFacts','PaperRawEntryRegistration','PaperRawEntryProbe','PaperRawEntryEdit','PaperRawDispatch','PaperRawDispatchMean']
        assert all(n in progress['compiled_modules'] for n in names)
        source_pins={n:dict(sha256=sha((HERE/(n+'.lean')).read_bytes())) for n in names}
        assert all(item['sha256']==manifest['sources'][n]['sha256'] for n,item in source_pins.items())
        value=dict(schema_version=1,**pins(7,12),counter_reset=False,after_attempt=12,
          next_strategy_attempts=list(range(13,19)),compiled_phase_sources=source_pins,
          source_bound_compile_evidence='bfs/formal/paper/evidence/rawentry_12/progress.json',
          acceptance_credit=False,whole_raw_API_proved=False,
          exact_missing_endpoint='The unchanged complete RAW_ENTRY_TARGETS.correct_mean, including actual automatic endpoint registration. The final root was skipped because the margin dependency left a reflexive length inequality open.',
          observed_causes=[
            '07: split selected the inner insertion predicate rather than the actual guard; use the exact named guard proposition.',
            '08: all dispatch proof goals closed; warning-as-error rejected deprecated if_pos/if_neg aliases.',
            '09: guard/inert/dispatch phase compiled; prefix is a reserved binder token and two Closed properties do not depend on records.',
            '10: composed phase correct except cutoff reassociation and finite-mean distributivity.',
            '11: registered dispatch correctness/invariant/expected-cost composition compiled. Endpoint limits needed direct finite length proofs and membership constructors.',
            '12: all eight phase modules compiled, and the endpoint-margin proof had only V.length+1 <= V.length+1 left. Full raw API root was not reached and gets no credit.'
          ],
          strategy_change='Freeze the eight compiled phase sources and stop modifying their algebra. Work only at the final API/source boundary: exact source value equalities, explicit old/new universe and budget views, derived endpoint margins and finite-mean monotonicity/distributivity. Use direct reflexivity for the remaining length fact. No new runtime program or representation.',
          original_algorithm_and_full_target_preserved=True,no_limits_increased=True,
          acceptance='The complete original theorem must compile, then undergo the unchanged canonical exact-type/allowed-axiom/fresh imported-kernel audit. A compiled phase or this review is not acceptance.',
          stop_rule='No attempt 19 without another source-bound review; no counter reset, target weakening, extra backend requirement or unjustified cost assumption.')
        path.write_bytes((json.dumps(value,indent=2)+'\n').encode())
        validate_attempt(13)
        print(json.dumps(dict(path=path.relative_to(ROOT).as_posix(),sha256=sha(path.read_bytes()),validated=True,acceptance_credit=False)))
        return
    path=HERE/'RAW_ENTRY_STRATEGY_REVIEW.json'
    if sys.argv[1]=='record':
        assert not path.exists()
        value=dict(schema_version=1,**pins(),counter_reset=False,reviewed_attempts=[1,2,3,4,5,6],
          whole_raw_API_proved=False,acceptance_credit=False,
          exact_missing_endpoint='RAW_ENTRY_TARGETS.correct_mean; registration/probe/edit compose, but the raw dispatch and final automatic-registration join have not passed.',
          observed_causes=[
            '01: record-update layout rejected before any algorithm proof; original tokens retained.',
            '02: local binder given rejected; alpha-only repair with original bytes retained.',
            '03: registration/edit numeric aliases and guard read replies were not normalized for the existing laws.',
            '04: registration and edit compiled; guard option split left its local idle alias opaque.',
            '05: guard compiled; broad Result congruence expanded recursive phases and timed out; cache normalization equivalence was missing.',
            '06: phase opacity eliminated the timeout; generic congruence still requested non-arithmetic goals, and simplification stopped before record eta equality. DispatchMean was skipped, so its draft has no compilation credit.'
          ],
          rejected_strategy='Broad congruence/omega and unrestricted definitional reduction of the whole recursive execution.',
          replacement_strategy='Keep recursive phases opaque. Prove scalar Result reassociation by Nat.add_assoc, rewrite the already proved normalization value law, then close record eta by rfl. Feed these exact value/charge equalities into separate old-state registration, guard, inert-edit and cached-active laws. Normalize each local budget/state view before arithmetic; never unfold a request loop to solve a scalar goal.',
          no_new_representation_layer=True,no_algorithm_or_target_weakening=True,no_limits_increased=True,
          next_strategy_attempts=[7,8,9,10,11,12],
          next_exit='Complete the same frozen raw API one-step theorem; fresh canonical type/axiom/imported-kernel audit is required for acceptance. Histories and D4 remain separate.',
          stop_rule='After attempt 12, another source-bound strategy review is mandatory. No reset, blind retry, stronger assumptions or concrete backend expansion.')
        path.write_bytes((json.dumps(value,indent=2)+'\n').encode())
    value=json.loads(path.read_bytes())
    current=pins()
    assert all(value[key]==current[key] for key in current)
    assert value['counter_reset'] is False and value['next_strategy_attempts']==list(range(7,13))
    print(json.dumps(dict(review_path=path.relative_to(ROOT).as_posix(),sha256=sha(path.read_bytes()),validated=True,acceptance_credit=False)))

if __name__=='__main__':main()
