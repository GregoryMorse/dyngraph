"""Source-bound strategy review after the six numbered D4 diagnostics."""
from pathlib import Path
import hashlib,json
from certificate_peak_prepare import HERE,sha,check_target,write
from resource_limits import require_memory_budget
require_memory_budget(history=False)
check_target()
out=HERE/'evidence/certificatepeak_review_06';out.mkdir(exist_ok=False)
diagnostics=[]
for attempt in range(1,7):
    d=HERE/f'evidence/certificatepeak_{attempt:02d}'
    launch=json.loads((d/'launch.json').read_bytes());failure=json.loads((d/'failure.json').read_bytes())
    obs=json.loads((d/'observation.json').read_bytes())
    assert obs['unit']['MainPID']=='0' and obs['unit']['ActiveState'] in ['inactive','failed']
    assert failure['failed_modules']
    diagnostics.append(dict(attempt=attempt,input_sha256=launch['input_sha256'],failed_modules=failure['failed_modules'],
        **{key+'_path':(d/(key+'.json')).relative_to(HERE).as_posix() for key in ['launch','failure']},
        **{key+'_sha256':sha((d/(key+'.json')).read_bytes()) for key in ['launch','failure']}))
sources={}
for p in HERE.glob('PaperCertificatePeak*.lean'):
    (out/p.name).write_bytes(p.read_bytes());sources[p.name]=sha(p.read_bytes())
write(out/'review.json',dict(schema_version=1,reviewed_attempts=list(range(1,7)),next_attempts=list(range(7,11)),
    target_sha256=sha((HERE/'CERTIFICATE_PEAK_TARGETS.json').read_bytes()),diagnostics=diagnostics,sources=sources,
    acceptance_credit=False,whole_paper_verified=False,full_space_proved=False,
    assessment=[
      '01: snapshot projections and list Nodup elaboration in Basic; no mathematical counterexample.',
      '02-03: Record presence proof normalization and Nat projections; Record compiled in 04.',
      '04: both pop branches needed the output projection normalized in the second conjunct; Grow compiled in 05.',
      '05: reclaim induction needed explicit snapshot endpoints, branch data rewrite and append association; Reclaim compiled in 06.',
      '06: Source only: normalize cleared node-count before omega, preserve the Supported proof term and introduce the target let before point binders.',
      'Program/Model frozen bytes and all three Main headers including all previous time conclusions are unchanged.',
      'No supplied peak/count, output, traversal budget, ownership invariant or whole-space premise was added.'
    ],
    revised_strategy=[
      'All remaining submissions use complete Mean target closure, not another isolated helper root.',
      'Reuse the now compiled Basic/Record/Grow/Reclaim proofs without rewriting their mathematics.',
      'Source composes deletion/subset, one boundary fork and monotone recording; Bound derives both endpoint sizes from actual models.',
      'Initialization derives the peak from the actual seeded search and final recorded-size theorem.',
      'History derives every ownership boundary from the existing Schedule and maintained correctness models.',
      'Perform fresh canonical type/kernel/axiom checks before credit; these diagnostic compilation runs are not acceptances.',
      'After ten submissions stop this approach for a new source-bound review; never reset the attempt count.'
    ]))
print(json.dumps(dict(reviewed=6,next_attempt=7,target_unchanged=True,acceptance_credit=False)))
