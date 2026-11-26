"""Source-bound six-submission review; no Lean acceptance is inferred."""
from pathlib import Path
import hashlib,json,sys,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import declarations
sha=lambda d:hashlib.sha256(d).hexdigest()
def main():
    require_memory_budget(history=False)
    target=json.loads((HERE/'TIME_CLAUSES_TARGETS.json').read_bytes())
    assert sha((ROOT/target['model']).read_bytes())==target['model_sha256']
    assert declarations((ROOT/target['source']).read_bytes())=={'initialized_correct_mean':('theorem',target['target_header'])}
    path=HERE/'TIME_CLAUSES_STRATEGY_REVIEW.json';assert not path.exists()
    attempts=[]
    for n in range(1,7):
        out=HERE/f'evidence/timeclauses_{n:02d}'
        launch=json.loads((out/'launch.json').read_bytes());observed=json.loads((out/'observation.json').read_bytes())
        assert observed['unit']['MainPID']=='0' and observed['failure']['stage']=='compile'
        assert sha((out/'sources.zip').read_bytes())==launch['input_sha256']
        logs={name+'.log':sha((out/(name+'.log')).read_bytes()) for name in observed['failure']['failed_modules']}
        attempts.append(dict(attempt=n,input_sha256=launch['input_sha256'],failed=observed['failure']['failed_modules'],logs=logs))
    before=json.loads((HERE/'evidence/timeclauses_06/draft_targets.json').read_bytes())['declarations']
    modules=sorted(before)
    sources={}
    for module in modules:
        data=(HERE/(module+'.lean')).read_bytes();current=declarations(data)
        assert all(json.loads(json.dumps(current[name]))==value for name,value in before[module].items())
        sources[module]=dict(sha256=sha(data),source_utf8=data.decode(),physical_lines=len(data.splitlines()))
        assert len(data.splitlines())<=10000
    log=(HERE/'evidence/timeclauses_06/compile_PaperTimeClausesBounds.log').read_bytes()
    assert b'This simp argument is unused' in log and b'ite_false' in log
    review=dict(schema_version=1,card='timeclauses',after_submission=6,next_approach_submissions=list(range(7,13)),counter_reset=False,
        frozen_target_sha256=sha((HERE/'TIME_CLAUSES_TARGETS.json').read_bytes()),model_bytes_unchanged=True,complete_target_header_bytes_unchanged=True,
        targets_weakened=False,previous_helper_headers_unchanged=True,attempts=attempts,
        diagnosis='Six sequential diagnostics: degree helper definitional equalities/reserved binder, explicit guard reduction and suffix unfolding. Submission 6 has only one unused simp argument in Bounds; Model and Degrees compile, History and Mean remain unverified.',
        new_strategy_id='typed_scalar_bounds_before_dependent_history_induction',
        change='Derive the two normalized scalar coefficient inequalities in a single typed source lemma; dependent CallTree induction only multiplies these proved inequalities by sample count. Normalize initialized total in a typed scalar inequality before multiplying. Remove the diagnosed unused simp argument. No algorithm, model, target header, primitive law or accepted parent changes.',
        failed_log_sha256=sha(log),resource_caps_unchanged=True,strict_linter_unchanged=True,
        source_snapshot=sources,acceptance_credit=False)
    path.write_bytes((json.dumps(review,indent=2)+'\n').encode())
    print(json.dumps(dict(review=path.relative_to(ROOT).as_posix(),sha256=sha(path.read_bytes()),counter_reset=False,acceptance_credit=False)))
if __name__=='__main__':main()
