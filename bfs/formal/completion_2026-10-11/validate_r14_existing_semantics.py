"""Reconcile unchanged mathematical sources with the pinned fresh 6103 audit."""
from pathlib import Path
import hashlib,json,re,zipfile
TARGETS={
 'LEX:prop:transp':('TranspositionValidity',['graph_edges','rooted_witness','transposable_witness','not_equivalence','no_classification']),
 'LEX:prop:sep':('SeparationGraphs',['built_rooted','old_orders','actual_slice_projections','same_projection','different_certificate',
   'deletion_applicable','separation_witness','updated_orders_iff','all_post_orders_differ']),
 'LEX:thm:instability':('Instability',['path_edges_exact','shortcut_edges_exact','sparse_family','single_arc','general_instability'])}
MAIN={'LEX:prop:transp':'no_classification','LEX:prop:sep':'separation_witness','LEX:thm:instability':'general_instability'}

def validate(h):
 root=h.parents[2]
 def read(p):return json.loads(p.read_text(encoding='utf-8-sig'))
 def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 plan=read(h/'PLAN.json');baseline=h/'baseline_audit_receipts.json'
 evidence=next(r for r in plan['rounds'] if r['id']=='R01')['gate_evidence']
 assert sha(baseline)==next(e['sha256'] for e in evidence if e['path'].endswith('/baseline_audit_receipts.json'))
 b=read(baseline);report=root/b['fresh_report_path'];assert sha(report)==b['fresh_report_sha256']
 a=read(report);assert a['status']=='complete' and a['theorem_count']==6103
 assert a['toolchain']=='leanprover/lean4:v4.35.0-rc3' and '470d5ce1400764999581fd26d5d72b00d990b0f4' in a['lean_version']
 assert a['fresh_source_build'] and a['fresh_kernel_replay'] and a['warnings_as_errors'] and a['sources_only_no_old_compiled_objects']
 kernel=a['kernel_replay'];assert kernel['status']=='passed' and kernel['fresh'] and kernel['includes_imports'] and kernel['covers_all_project_modules']
 archive=root/'tmp/bfs_full_lean_2026-10-03/remote_whole_6103_source_4_35.zip'
 assert sha(archive)==a['source_archive_sha256']
 origins=read(h/'scope_manifest.json')['source_sha256'];closure={};claims={}
 parts=re.split(r'(?m)(?=^@?DynamicLexBFS\.)',a['literal_types'])
 types={}
 for part in parts:
  match=re.match(r'@?(DynamicLexBFS\.[\w.\']+)(?=\s|:)',part)
  if match:assert match[1] not in types;types[match[1]]=part.rstrip()
 with zipfile.ZipFile(archive) as z:
  def visit(module):
   if module in closure:return
   assert module in kernel['covered_project_modules'],module
   relative=origins[module]['path'];assert relative in a['sources_sha256'],module
   path=root/relative;source=path.read_bytes();digest=hashlib.sha256(source).hexdigest()
   assert digest==a['sources_sha256'][relative]==origins[module]['sha256'],module
   assert source==z.read(module+'.lean'),module
   closure[module]=dict(path=path.relative_to(root).as_posix(),sha256=digest)
   for dep in re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',source.decode('utf-8'),re.M):
    if dep in a['modules']:visit(dep)
  for claim,(module,endpoints) in TARGETS.items():
   visit(module);text=(root/closure[module]['path']).read_text(encoding='utf-8')
   ns=re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$',text,re.M);assert len(ns)==1
   names=[ns[0]+'.'+name for name in re.findall(r'^theorem ([A-Za-z0-9_]+)',text,re.M)]
   for name in names:
    assert a['statements'][name]['module']==module and name in types
    assert ' '.join(a['statements'][name]['statement'].split()) in ' '.join(text.split())
    found=re.findall("'"+re.escape(name)+r"' (?:depends on axioms: \[([^]]*)\]|(does not depend on any axioms))",a['axiom_output'])
    assert len(found)==1,name
    used=[value.strip() for value in found[0][0].split(',') if value.strip()]
    assert used==a['axioms'][name] and set(used)<={'propext','Classical.choice','Quot.sound'}
   selected={ns[0]+'.'+name:dict(concluding_type=types[ns[0]+'.'+name],source_statement=a['statements'][ns[0]+'.'+name]['statement']) for name in endpoints}
   main=ns[0]+'.'+MAIN[claim]
   claims[claim]=dict(module=module,source=closure[module],all_checked_declarations=names,
     concluding_declaration=main,concluding_type=types[main],source_statement=a['statements'][main]['statement'],supporting_endpoints=selected)
 return dict(status='passed_existing_fresh_source_type_axiom_kernel_and_current_dependency_reconciliation',
  toolchain=a['toolchain'],baseline_report=b['fresh_report_path'],baseline_report_sha256=b['fresh_report_sha256'],
  source_archive=archive.relative_to(root).as_posix(),source_archive_sha256=sha(archive),current_source_closure=closure,
  claims=claims,checked_existing_declarations=sum(len(c['all_checked_declarations']) for c in claims.values()),
  new_declarations=0,new_verification_run=False,whole_paper_verified=False)

if __name__=='__main__':
 h=Path(__file__).resolve().parent;result=validate(h)
 (h/'R14_existing_semantics_precheck.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(dict(status=result['status'],claims=list(result['claims']),
  current_source_modules=len(result['current_source_closure']),existing_declarations=result['checked_existing_declarations'],new_declarations=0)))
