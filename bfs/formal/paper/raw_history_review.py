"""Source-bound six-attempt review; compilation is never acceptance."""
from pathlib import Path
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
def sha(data):return hashlib.sha256(data).hexdigest()

def pins():
    from round_hygiene import raw_read
    review_path=HERE/'RAW_HISTORY_STRATEGY_REVIEW.json'
    frozen=json.loads(review_path.read_bytes()) if review_path.is_file() else None
    attempts=[]
    for n in range(1,7):
        folder=HERE/f'evidence/rawhistory_{n:02d}'
        launch=json.loads(raw_read(folder/'launch.json'));state=json.loads(raw_read(folder/'observation.json'))
        failure=json.loads(raw_read(folder/'failure.json'))
        assert state['unit']['MainPID']=='0' and failure['stage']=='compile' and failure['failed_modules']
        paths=[ROOT/p for p in frozen['attempts'][n-1]['files']] if frozen else sorted(folder.iterdir())
        files={p.relative_to(ROOT).as_posix():sha(raw_read(p)) for p in paths}
        assert launch['input_sha256']==files[(folder/'sources.zip').relative_to(ROOT).as_posix()]
        attempts.append(dict(attempt=n,input_sha256=launch['input_sha256'],files=files))
    return dict(complete_target_sha256=sha((HERE/'RAW_HISTORY_TARGETS.json').read_bytes()),attempts=attempts)

def validate(attempt):
    assert 1<=attempt<=12
    if attempt<=6:return
    review=json.loads((HERE/'RAW_HISTORY_STRATEGY_REVIEW.json').read_bytes())
    assert all(review[k]==v for k,v in pins().items())
    assert not review['counter_reset'] and attempt in review['next_approach_submissions']==list(range(7,13))
    for module,digest in review['compiled_phase_sources'].items():assert sha((HERE/(module+'.lean')).read_bytes())==digest

def main():
    path=HERE/'RAW_HISTORY_STRATEGY_REVIEW.json';assert sys.argv[1]=='record' and not path.exists()
    manifest=json.loads((HERE/'evidence/rawhistory_06/sources.json').read_bytes())
    progress=json.loads((HERE/'evidence/rawhistory_06/progress.json').read_bytes())
    phases=['PaperRawHistoryProgram','PaperRawHistoryModel','PaperRawHistorySchedule','PaperRawHistoryBounds']
    assert all(m in progress['compiled_modules'] for m in phases)
    assert 'PaperRawHistoryTrace.lean:38:6' in (HERE/'evidence/rawhistory_06/compile_PaperRawHistoryTrace.log').read_text(encoding='utf8')
    value=dict(schema_version=1,**pins(),after_submission=6,counter_reset=False,next_approach_submissions=list(range(7,13)),
      compiled_phase_sources={m:manifest['sources'][m]['sha256'] for m in phases},
      acceptance_credit=False,whole_paper_verified=False,
      observed_causes=[
        '01-02: the explicit constructor pattern omitted already-fixed generic parameters. No history theorem was reached.',
        '03: Run is Prop, so recursive inspection cannot compute a new proposition. The original unelaborated specification is retained.',
        '04: the proof-only Type schedule has identical existing Run fields/indices. The same numeric/call predicates elaborate; unused binder warnings remained.',
        '05: the strict defProp linter requires theorem for the proof-valued erasure. No linter was disabled.',
        '06: program, numeric model, both-direction source connection/literal equations and all numeric-envelope lemmas compiled. The trace induction has one empty-history goal: its protected run definition was not explicitly unfolded. The recursive case and mean composition produced no other error; the final caller was skipped and has no credit.'
      ],
      rejected_strategy='Recursive proposition computation from a Prop execution proof, then relying on definitional transparency of the protected history program.',
      replacement_strategy='Freeze the four compiled phase modules. Retain the proven existing-Run/schedule connection and exact numeric/CallTree equations. Normalize base/cons run values and charges explicitly before arithmetic. Finish only the history induction and initialized caller using actual returned witnesses. No more model redesign or representation layer.',
      exact_missing_endpoint='Both unchanged complete RAW_HISTORY_TARGETS headers: actual raw API histories and actual initialized histories, every call common representation/mean, final invariant and summed expectation.',
      complete_target_headers_preserved=True,algorithm_source_bytes_preserved=True,
      all_presentation_changes_disclosed_in=['RAW_HISTORY_PATTERN_REPAIR.json','RAW_HISTORY_PATTERN_REPAIR_V2.json','RAW_HISTORY_PRESENTATION_REPAIR.json','RAW_HISTORY_BINDER_REPAIR.json','RAW_HISTORY_ERASE_REPAIR.json'],
      domain_boundary='Numeric-only source/address/record-capacity legality remains explicit. Global finite domains and simultaneous mathematical space are D4; no total-cost, future table/model or termination premise is introduced.',
      resource_caps_and_strict_linters_unchanged=True,
      stop_rule='No attempt 13 without another source-bound review; no reset, target weakening, blind retry or backend expansion.')
    path.write_bytes((json.dumps(value,indent=2)+'\n').encode())
    validate(7)
    print(json.dumps(dict(review_path=path.relative_to(ROOT).as_posix(),sha256=sha(path.read_bytes()),validated=True,acceptance_credit=False)))

if __name__=='__main__':main()
