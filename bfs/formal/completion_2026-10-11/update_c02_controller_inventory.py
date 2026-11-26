"""Pin reviewed controller sites; keep exhaustiveness open until IR closure review."""
from pathlib import Path
import hashlib
import json
import re
import runpy
import sys
import zipfile

H=Path(__file__).resolve().parent
ROOT=H.parents[2]
sys.path.insert(0,str(ROOT/'bfs/formal'))
from resource_limits import require_memory_budget
require_memory_budget()
read=lambda path:json.loads(path.read_text(encoding='utf-8'))
sha=lambda data:hashlib.sha256(data).hexdigest()
current=read(H/'C02_IR_INVENTORY_runtime_v2/source_pin_963.json')
assert current['attempt']==963
card=read(H/'C02_CONTROLLER_CARD.json')
advance=card.get('unlink_advance_development',{})
advance_checked=advance.get('status','').startswith('closed_')
unlink=card.get('unlink_controller_development',{})
unlink_checked=unlink.get('status','').startswith('closed_')
observation=card.get('observation_development',{})
observation_checked=observation.get('status','').startswith('closed_')
frame_control=card.get('frame_control_development',{})
frame_control_checked=frame_control.get('status','').startswith('closed_')
producer=card.get('producer_development',{})
producer_checked=producer.get('status','').startswith('closed_')
preparation=card.get('preparation_development',{})
preparation_checked=preparation.get('status','').startswith('closed_')
preparation_note=(' B2 component checked at '+str(preparation['exit_check'])+
    ': all finite preparation branches and stack restore preserve original complete CPU/Option/canonical15word frame,with core selected charge/bound+84. Four explicit fixed assignments preserve Made across snapshots;wrapper+88,21fixed output words. Ready/install,accepted dispatch,source/placement,whole history and simultaneous allocated RAM remain.' if preparation_checked else '')
producer_note=(' B1 component checked at '+str(producer['exit_check'])+
    ': actual full selector and candidate consume word-register operands without logical decoding; original complete CPU, Option Made, all three canonical payload words and selected charge/bound plus 17 compose. Frame preparation, ready/install, accepted dispatch, source/placement and whole history remain.' if producer_checked else '')
frame_control_note=(' Component checked at '+str(frame_control['exit_check'])+
    ': complete selector, both frame-return paths and actual rejection have finite word programs, original CPU/result refinement and selected bounds. Full preparation/ready/accepted controls and whole history remain.' if frame_control_checked else '')
observation_note=(' Component checked at'+str(observation['exit_check'])+
    ':source-once word capture,actual15-field snapshot<=676 and original decision result/bound+5. Fixed17word output/auxiliary registers are explicit;whole-history substitution and placement remain.' if observation_checked else '')
unlink_note=(' Composed actual finite unlink controller checked at'+str(unlink['exit_check'])+
    ';original-state/physical refinement,stored fuel/depth termination and selected back-edge cost. Whole-history substitution remains.' if unlink_checked else '')
sites=[
 ('startup','C02.2c,C03.1','CPUCostedStart','initial','Input-memory function encoding and initial register/base/mask records;graph loading is a distinct obligation.'),
 ('startup_source','C02.2c','CPUCostedStart','raw','Constructed source/program data and actual startup;executed selected count alone does not account for all construction.'),
 ('lookup','C02.2e','CPURoundRuntime','advance','Finite literal guard branches and lookup loop checked at949/963;substitution into the whole resident pipeline remains.'),
 ('unlink_advance','C02.2b','CPUUnlinkAdvance','run',
  ('Fuel,cursor,node-tag and key/query decisions;finite code,full raw-state and exact selected-charge equality checked at'+str(advance['exit_check'])+'. Outer loops/history remain.' if advance_checked else
   'Fuel,cursor,node-tag and key/query decisions;finite code and exact state/selected-cost endpoints prepared at964,unaccepted.')),
 ('unlink_descent','C02.2b,C02.2e','CPUUnlinkDescentStep','run',unlink_note or 'Round exit,conditional stored-depth increment and backward edge;derive actual fuel decrease.'),
 ('unlink_unwind','C02.2b,C02.2e','CPUUnwindStep','run',unlink_note or 'Actual depth-zero test,depth decrement,resume and backward edge;derive actual depth decrease.'),
 ('resume','C02.2b,C02.2e','CPUResume','run',unlink_note or 'Pop saved fields,compare actual cursor with saved next,and select back or restore/write paths.'),
 ('decision','C02.2b','CPUDecision','run',observation_note or 'Option output,word read,arithmetic step and data-dependent branch in finite decision code.'),
 ('dispatch','C02.2b','CPUDispatch','run',('Actual rejected path is compiled; accepted handler and full Option(Frame) dispatch remain.'+frame_control_note) if frame_control_checked else 'Actual Option(Frame) dispatch to rejected or accepted execution.'),
 ('selector','C02.2b','CPUSelector','run',frame_control_note or 'Compose actual stored save, normalization, decision and restore with original Option-word result and complete selected charge.'),
 ('frame_return','C02.2b','CPUFrameReturn','run',frame_control_note or 'Compose both actual frame-return paths and payload registers, including entered-frame preparation and callback.'),
 ('producer_candidate','C02.2b','CPUProducer','run',producer_note or 'Actual Option-word bind, dynamic candidate operands, and Made payload; finite word operations must use the produced registers without logical decoding.'),
 ('frame_preparation','C02.2b','CPUFramePreparation','run',preparation_note or 'Actual target-choice, computed tests, reservation and selected frame payload, including stored save/restore stack state.'),
 ('ready_install','C02.2b','CPUReady','run','Actual birth, metadata creation, frame installation and Option payload controls; derive represented ready state.'),
 ('accepted_finish','C02.2b','CPUAccepted','run','Compile the actual protected core and commit, retain accepted flag and frame, then wire full dispatch. Rejection proof does not close this branch.'),
 ('word_observation','C02.2b,C02.2f','CPUWordRead','value',observation_note or 'Actual extra.value RAM read and narrowing to a data word,after the charged source program.'),
 ('frame_packaging','C02.2b,C02.2f,C04','CPUReadFields','run',observation_note or 'Field-list iteration,word extraction and host put into returned records;bound/implement packing and allocation.'),
 ('input_construction','C02.2c,C02.2f','CPUInputRuntime','raw','Input-source list/program construction and interpretation;account for actual source/operand creation.'),
 ('complete_call_sharing','C02.2e,C02.2f','CPUCompleteCall','run','IR confirms complete-step recomputation after copied already executed it. Share the first result in the RAM driver;do not assume free old-state replay.'),
 ('initialization_results','C02.2c,C02.2e,C02.2f','CPUInitializeFull','run','Repeated initialized-result expressions and returned frame packaging;review actual IR evaluation/sharing.'),
 ('history_driver','C02.2d,C02.2e,C02.2f','CPUCompleteHistory','run','Finite input-list recursion,edit/raw unpacking,current frame and continuation handling;replace with a reusable streaming buffer.'),
 ('low_level_control','C02.2b,C02.2f','PrimitiveRuntime','step','Stored pc/next/fuel tests and primitive-cycle control;distinguish instruction semantics from enclosing uncharged control.')]
rows=[]
with zipfile.ZipFile(ROOT/current['source_archive']) as archive:
    for ident,owners,suffix,name,work in sites:
        module=('WordHashCommon'+suffix if suffix=='PrimitiveRuntime' else 'WordHashCommonBackend'+suffix)
        data=archive.read('source/'+module+'.lean')
        assert sha(data)==current['source_sha256'][module]
        text=data.decode()
        match=re.search(r'^def '+re.escape(name)+r'\b.*?(?=^def |^abbrev |^theorem |^attribute |^section|^end |\Z)',text,re.M|re.S)
        assert match,(module,name)
        rows.append(dict(id='CINV:'+ident,owners=owners.split(','),module=module,declaration=name,
            source_archive=current['source_archive'],source_entry='source/'+module+'.lean',
            source_sha256=sha(data),declaration_sha256=sha(match[0].encode()),
            source_line=text[:match.start()].count('\n')+1,work=work,status='remaining_or_partial_as_described'))
snapshot=H/'C02_IR_INVENTORY_runtime_v2/partial_snapshot_126.json'
evidence=read(snapshot)
run=evidence['declarations']['DynamicLexBFS.WordHashCommonBackendCPUCompleteCall.run._redArg']['body']
copied=evidence['declarations']['DynamicLexBFS.WordHashCommonBackendCPUCompleteCall.copied._redArg']['body']
assert 'CPUCompleteCall.copied._redArg' in run and 'CPUCompleteStep.run._redArg' in run and 'CPUCompleteStep.run._redArg' in copied
tail=H/'C02_IR_INVENTORY_runtime_tail'
closure_review=None
if (tail/'results.zip').exists():
    assert sha((tail/'results.zip').read_bytes())==read(tail/'retrieval.json')['sha256']
    with zipfile.ZipFile(tail/'results.zip') as result:
        progress=read(tail/'observation.json')['progress']
        graph=json.loads(result.read('callgraph.json')) if 'callgraph.json' in result.namelist() else None
    closure_review=dict(results=(tail/'results.zip').relative_to(ROOT).as_posix(),
        results_sha256=sha((tail/'results.zip').read_bytes()),stage=progress['stage'],
        compiled_modules=len(progress['completed']),source_closure_complete=bool(graph and graph['source_closure_complete']),
        reached_symbols=len(graph['reached']) if graph else None,
        resolved_functions=len(graph['declarations']) if graph else None,
        explicit_constructor_boundaries=len(graph['constructor_boundaries']) if graph else None,
        namespace_filter='DynamicLexBFS.',nonproject_Lean_runtime_calls_and_allocations_cost_classified=False,
        remaining_function_exports=graph['missing'] if graph else None)
inventory=dict(status='source_pinned_reviewed_sites_cost_classification_pending',
    delivery_obligation='C02.2a',root='DynamicLexBFS.WordHashCommonBackendCPUCostedHistory.run',
    scope='Actual state-only dictionary history and its startup/initializer/call chain;compiler-IR census is an inventory aid,not a runtime theorem.',
    reviewed_sites=rows,exhaustiveness_established=False,IR_export_in_progress=False,
    compiled_value_closure_review=closure_review,
    checked_unlink_control=(dict(path=unlink['progress'],sha256=unlink['progress_sha256']) if unlink_checked else None),
    checked_observation_component=(dict(path=observation['progress'],sha256=observation['progress_sha256']) if observation_checked else None),
    checked_frame_control_component=(dict(path=frame_control['progress'],sha256=frame_control['progress_sha256']) if frame_control_checked else None),
    checked_word_producer_component=(dict(path=producer['progress'],sha256=producer['progress_sha256']) if producer_checked else None),
    checked_word_preparation_component=(dict(path=preparation['progress'],sha256=preparation['progress_sha256']) if preparation_checked else None),
    complete_call_recomputation=dict(status='confirmed_in_compiled_IR',
        snapshot=snapshot.relative_to(ROOT).as_posix(),snapshot_sha256=sha(snapshot.read_bytes()),
        run_body_sha256=sha(run.encode()),copied_body_sha256=sha(copied.encode()),
        required_remedy='Share the single executed complete-step result before frame extraction and Boolean return in the final RAM driver.',
        closed_by_existing_selected_counter=False),whole_paper_verified=False)
path=H/'C02_CONTROLLER_INVENTORY.json'
path.write_text(json.dumps(inventory,indent=2)+'\n',encoding='utf-8')
lines=['# Remaining controller inventory','',
    'This source-pinned list records reviewed runtime sites. C02.2a remains open until every runtime operation has a charged implementation or an elimination theorem. Compiler-value closure is inventory evidence,not a complete cost theorem.','',
    '**Confirmed sharing obligation:** compiled `CPUCompleteCall.run` calls `copied`,which executes `CPUCompleteStep.run`,then executes the complete step again for its Boolean. The final RAM driver must share that result. An old-state replay cannot be treated as free. The selected counter receipt does not discharge this obligation.','',
    '[Source locations,hashes and IR evidence](C02_CONTROLLER_INVENTORY.json).','',
    '| ID | Owners | Actual source | Work remaining |','| --- | --- | --- | --- |']
if closure_review:
    lines[2:2]=[
        f"The bounded compiler export completed {closure_review['compiled_modules']} modules: "
        f"{closure_review['reached_symbols']} reached project symbols, "
        f"{closure_review['resolved_functions']} exported functions and "
        f"{closure_review['explicit_constructor_boundaries']} source-pinned constructor boundaries. "
        f"Project-value closure complete: {closure_review['source_closure_complete']}. "
        'This census follows `DynamicLexBFS` references;it does not classify or charge Lean library/runtime calls or allocations.','']
for row in rows:
    lines.append('| '+row['id']+' | '+', '.join(row['owners'])+' | `'+row['module']+'.'+row['declaration']+'`:'+str(row['source_line'])+' | '+row['work']+' |')
(H/'C02_CONTROLLER_INVENTORY.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')
cp=H/'C02_CONTROLLER_CARD.json'
card=read(cp)
card['controller_inventory']=dict(path=path.relative_to(ROOT).as_posix(),sha256=sha(path.read_bytes()),exhaustiveness_established=False)
card['substeps'][0]['inventory']=card['controller_inventory']
card['concrete_sharing_obligation']=inventory['complete_call_recomputation']
card['accepted_component_statements']=sum(read(ROOT/card[key]['progress'])['new_statements']
for key in ['branch_development','lookup_factored_development','unlink_advance_development','unlink_controller_development','observation_development','frame_control_development','producer_development','preparation_development']
    if card.get(key,{}).get('status','').startswith('closed_'))
if 'unlink_advance_development' in card:
    card['unlink_advance_development']['scope']=('Four actual unlink-advance guards and original leaves in finite CPUTarget code;raw-state and exact selected-cost equivalence '+('checked.' if advance_checked else 'pending.')+' Descent/unwind,resume,source/placement and whole history remain.')
cp.write_text(json.dumps(card,indent=2)+'\n',encoding='utf-8')
sys.argv=[str(H/'update_completion_ledger.py')]
runpy.run_path(sys.argv[0],run_name='__main__')
print(json.dumps(dict(reviewed_sites=len(rows),compiled_IR_recomputation_confirmed=True,inventory_exhaustive=False,whole_paper_verified=False)))
