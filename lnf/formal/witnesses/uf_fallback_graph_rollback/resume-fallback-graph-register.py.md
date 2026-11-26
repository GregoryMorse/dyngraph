import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess,ast
s=Path('/tmp/lnf-fallback-graph-register.py').read_text()
f=Path('lnf/formal');a=f/'witnesses/uf_fallback_graph_rollback'
for node in ast.parse(s).body:
 if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id in ['modules','closed','domain','residual'] for t in node.targets):exec(compile(ast.Module(body=[node],type_ignores=[]),'<registration constants>','exec'))
boundary=json.loads((a/'CONTROLLER_AUDIT_BOUNDARY.json').read_text());cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','-c','core.preloadIndex=false','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
def dump(path,data):
 with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
start=s.index("for name in ['DFS_D3_REVIEW.md'")
exec(compile(s[start:],'<resume after exact ledger render>','exec'))
