"""Source-bound six-submission review; no counter reset or acceptance credit."""
from pathlib import Path
import hashlib,json,sys,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import declarations
sha=lambda data:hashlib.sha256(data).hexdigest()
PATH=HERE/'GLOBAL_DOMAIN_STRATEGY_REVIEW.json'

def validate(attempt):
    assert 1<=attempt<=12,'A thirteenth submission requires a new source-bound review.'
    if attempt<=6:return
    review=json.loads(PATH.read_bytes())
    assert review['counter_not_reset'] and review['six_terminal_submissions_reviewed']
    assert review['target_sha256']==sha((HERE/'GLOBAL_DOMAIN_TARGETS.json').read_bytes())
    for entry in review['attempts']:
        for name,digest in entry['files'].items():assert sha((ROOT/name).read_bytes())==digest
    for module,digest in review['compiled_source_freeze'].items():assert sha((HERE/(module+'.lean')).read_bytes())==digest
    for module,headers in review['remaining_statement_freeze'].items():
        assert json.loads(json.dumps(declarations((HERE/(module+'.lean')).read_bytes())))==headers

def main():
    require_memory_budget(history=False)
    assert not PATH.exists()
    records=[]
    for attempt in range(1,7):
        folder=HERE/f'evidence/globaldomain_{attempt:02d}'
        launch=json.loads((folder/'launch.json').read_bytes())
        observation=json.loads((folder/'observation.json').read_bytes())
        assert observation['unit']['MainPID']=='0' and observation['unit']['ActiveState']=='failed'
        manifest=json.loads((folder/'sources.json').read_bytes())
        assert sha((folder/'sources.zip').read_bytes())==launch['input_sha256']
        with zipfile.ZipFile(folder/'sources.zip') as z:
            assert json.loads(z.read('sources.json'))==manifest
            for module,item in manifest['sources'].items():assert sha(z.read('source/'+module+'.lean'))==item['sha256']
        files={p.relative_to(ROOT).as_posix():sha(p.read_bytes()) for p in folder.iterdir() if p.is_file()}
        records.append(dict(attempt=attempt,files=files,failed_modules=json.loads((folder/'failure.json').read_bytes())['failed_modules']))
    last=json.loads((HERE/'evidence/globaldomain_06/progress.json').read_bytes())
    manifest=json.loads((HERE/'evidence/globaldomain_06/sources.json').read_bytes())
    compiled=['PaperGlobalDomainModel','PaperFiniteDomainSource','PaperGlobalDomainGrowth','PaperGlobalDomainWord']
    frozen={}
    for module in compiled:
        assert module in last['compiled_modules']
        digest=sha((HERE/(module+'.lean')).read_bytes())
        assert digest==manifest['sources'][module]['sha256'];frozen[module]=digest
    remaining=['PaperGlobalDomainStep','PaperGlobalDomainSafe','PaperGlobalDomainHistory']
    record=dict(schema_version=1,scope='Existing D4 finite numeric-domain target only',
        counter_not_reset=True,six_terminal_submissions_reviewed=True,maximum_attempt_after_review=12,
        target_sha256=sha((HERE/'GLOBAL_DOMAIN_TARGETS.json').read_bytes()),attempts=records,
        compiled_source_freeze=frozen,
        remaining_statement_freeze={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in remaining},
        findings=[
            'Semantic row, level, position, budget and universe bounds compile; polynomial and explicit bit-width bounds compile.',
            'Actual head/suffix/cleanup and normalization counter growth compiles. No traversal multiplicity or future invariant is assumed.',
            'Submissions 3-6 exposed constructor/let projection transport and tactic sequencing, rather than a failed mathematical growth inequality.',
            'Submission 6 has exactly six remaining errors, all H+2*[v].length<=H+48. Prove the literal singleton-length scalar once and reuse it.',
            'The prefix Safe induction and history wrapper are not yet elaborated because the dependency failed. They receive no acceptance credit.',
            'The original frozen word margin missed the existing parity-tag factor on initial slots. The separately preserved arithmetic witness and model repair disclose the strengthened initial margin.'],
        strategy_change='Freeze four compiled modules and every remaining statement. Replace repeated projection-sensitive arithmetic search in the singleton branch with one explicit scalar inequality and direct monotonicity. Elaborate the structural prefix induction using typed numeric margins, then compose the unchanged actual history theorem. No algorithm, primitive law, target relaxation, linter disable or resource increase.',
        acceptance_credit=False,whole_paper_verified=False)
    PATH.write_bytes((json.dumps(record,indent=2)+'\n').encode())
    validate(7)
    print(json.dumps(dict(review=PATH.relative_to(ROOT).as_posix(),sha256=sha(PATH.read_bytes()),six_terminal_attempts=6,
        compiled_modules_frozen=compiled,maximum_attempt=12,acceptance_credit=False)))

if __name__=='__main__':main()
