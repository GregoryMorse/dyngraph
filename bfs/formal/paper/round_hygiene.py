"""BFS-only recovery/size/privacy and Git checks for an accepted proof card.

This reuses the existing hygiene requirements; it does not replace
validate_evidence.py's theorem/type/axiom/kernel acceptance checks. It never
fetches checkpoints, starts jobs, stages files, commits, pushes or runs CI.
"""
from pathlib import Path
import argparse
from datetime import date
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import zipfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget


def sha(data):
    return hashlib.sha256(data).hexdigest()


def raw_read(path):
    if path.is_file():
        return path.read_bytes()
    # Retired attempt metadata remains recoverable by exact indexed Git bytes.
    # Close the reader before any later SSH or other external command.
    from evidence_storage import EvidenceStore, MANIFEST
    relative=path.relative_to(ROOT).as_posix()
    assert relative.startswith('bfs/formal/paper/evidence/')
    archive=EvidenceStore(MANIFEST)
    try:
        with archive.open_blob(archive.entries[relative]) as stream:
            return stream.read()
    finally:
        archive.close()


def read(path):
    return json.loads(raw_read(path))


def write(path,value):
    path.write_bytes((json.dumps(value,indent=2)+'\n').encode())


def git(*args):
    return subprocess.check_output(['git',*args],cwd=ROOT)


def check_reviewed_attempt(card,attempt):
    if card=='certificatespacefinal':
        from certificate_space_prepare import validate,check_target
        validate(attempt);check_target()
        folder=HERE/'evidence'/f'certificatespace_{attempt:02d}'
        diagnostic=read(folder/'diagnostic.json');manifest=read(folder/'sources.json')
        assert diagnostic['status']=='compile_only_no_acceptance' and diagnostic['modules']==manifest['dependency_order']
        assert diagnostic['source_sha256']=={m:e['sha256'] for m,e in manifest['sources'].items()}
        assert manifest['roots']==['PaperCertificateSpaceMean']
        assert diagnostic['resource_properties']['MemorySwapMax']=='0'
        assert 0<int(diagnostic['resource_properties']['MemoryMax'])<=8000000000
        return
    if card=='certificatepeakfinal':
        from certificate_peak_prepare import validate,check_target
        validate(attempt);check_target()
        folder=HERE/'evidence'/f'certificatepeak_{attempt:02d}'
        diagnostic=read(folder/'diagnostic.json');manifest=read(folder/'sources.json')
        assert diagnostic['status']=='compile_only_no_acceptance' and diagnostic['modules']==manifest['dependency_order']
        assert diagnostic['source_sha256']=={m:e['sha256'] for m,e in manifest['sources'].items()}
        assert manifest['roots']==['PaperCertificatePeakMean']
        assert diagnostic['resource_properties']['MemorySwapMax']=='0'
        assert 0<int(diagnostic['resource_properties']['MemoryMax'])<=8000000000
        return
    if card=='timeclausesfinal':
        from time_clauses_prepare import validate
        validate(attempt)
        folder=HERE/'evidence'/f'timeclauses_{attempt:02d}'
        diagnostic=read(folder/'diagnostic.json');manifest=read(folder/'sources.json')
        assert diagnostic['status']=='compile_only_no_acceptance' and diagnostic['modules']==manifest['dependency_order']
        assert diagnostic['source_sha256']=={m:e['sha256'] for m,e in manifest['sources'].items()}
        assert manifest['roots']==['PaperTimeClausesMean']
        assert diagnostic['resource_properties']['MemorySwapMax']=='0'
        assert 0<int(diagnostic['resource_properties']['MemoryMax'])<=8000000000
        return
    if card=='initializeddomainfinal':
        from initialized_domain_prepare import validate
        validate(attempt)
        folder=HERE/'evidence'/f'initializeddomain_{attempt:02d}'
        diagnostic=read(folder/'diagnostic.json');manifest=read(folder/'sources.json')
        assert diagnostic['status']=='compile_only_no_acceptance' and diagnostic['modules']==manifest['dependency_order']
        assert diagnostic['source_sha256']=={m:e['sha256'] for m,e in manifest['sources'].items()}
        assert manifest['roots']==['PaperInitializedDomainMean']
        assert diagnostic['resource_properties']['MemorySwapMax']=='0'
        assert 0<int(diagnostic['resource_properties']['MemoryMax'])<=8000000000
        return
    if card=='globaldomainfinal':
        from global_domain_prepare import validate
        validate(attempt)
        folder=HERE/'evidence'/f'globaldomain_{attempt:02d}'
        diagnostic=read(folder/'diagnostic.json');manifest=read(folder/'sources.json')
        assert diagnostic['status']=='compile_only_no_acceptance' and diagnostic['modules']==manifest['dependency_order']
        assert diagnostic['source_sha256']=={m:e['sha256'] for m,e in manifest['sources'].items()}
        assert manifest['roots']==['PaperGlobalDomainHistory']
        assert diagnostic['resource_properties']['MemorySwapMax']=='0'
        assert 0<int(diagnostic['resource_properties']['MemoryMax'])<=8000000000
        return
    if card=='rawhistoryfinal':
        from raw_history_review import validate
        validate(attempt)
        folder=HERE/'evidence'/f'rawhistory_{attempt:02d}'
        diagnostic=read(folder/'diagnostic.json');manifest=read(folder/'sources.json')
        assert diagnostic['status']=='compile_only_no_acceptance' and diagnostic['modules']==manifest['dependency_order']
        assert diagnostic['source_sha256']=={m:e['sha256'] for m,e in manifest['sources'].items()}
        assert manifest['roots']==['PaperRawHistoryMean']
        assert diagnostic['resource_properties']['MemorySwapMax']=='0'
        assert 0<int(diagnostic['resource_properties']['MemoryMax'])<=8000000000
        return
    if card=='rawentryfinal':
        from raw_entry_strategy_review import validate_attempt
        validate_attempt(attempt)
        folder=HERE/'evidence'/f'rawentry_{attempt:02d}'
        diagnostic=read(folder/'diagnostic.json')
        manifest=read(folder/'sources.json')
        assert diagnostic['status']=='compile_only_no_acceptance'
        assert diagnostic['modules']==manifest['dependency_order']
        assert diagnostic['source_sha256']=={m:e['sha256'] for m,e in manifest['sources'].items()}
        assert 'PaperRawEntryMean' in manifest['roots']
        assert diagnostic['resource_properties']['MemorySwapMax']=='0'
        assert 0<int(diagnostic['resource_properties']['MemoryMax'])<=8000000000
        return
    if 1<=attempt<=6:
        return
    if card=='initializerjoin' and 7<=attempt<=12:
        from evidence_storage import activate_history
        history=activate_history()
        review=read(HERE/'INITIALIZER_JOIN_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert not review['counter_reset'] and not review['targets_weakened'] and review['resource_caps_unchanged']
        assert review['approach']=='explicit_body_boundaries_typed_phase_views_and_readonly_transport'
        assert sha(raw_read(HERE/'INITIALIZER_JOIN_STRATEGY_REVIEW.md'))==review['review_sha256']
        assert sha(raw_read(HERE/'INITIALIZER_JOIN_TARGETS.json'))==review['frozen_target_sha256']
        assert sha(raw_read(HERE/'INITIALIZER_COMPOSITION_TARGETS.json'))==review['full_initializer_contract_sha256']
        assert sha(raw_read(HERE/'evidence/initializerjoin_00/PaperInitializerMean.lean'))==review['prehelper_algorithm_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        snapshot_path=ROOT/review['source_snapshot']
        assert snapshot_path==HERE/'INITIALIZER_JOIN_REVIEW_SOURCES.json'
        assert sha(raw_read(snapshot_path))==review['source_snapshot_sha256']
        for module,item in read(snapshot_path).items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            assert json.loads(json.dumps(declarations(data)))==item['targets']
            current=json.loads(json.dumps(declarations((HERE/(module+'.lean')).read_bytes())))
            assert all(current.get(name)==target for name,target in item['targets'].items())
        history.close()
        return
    if card=='initialdiscovery' and 7<=attempt<=12:
        review=read(HERE/'INITIAL_DISCOVERY_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert not review['counter_reset'] and not review['targets_weakened'] and review['resource_caps_unchanged']
        assert review['max_rec_depth_unchanged']==2048 and review['max_heartbeats_unchanged']==1000000
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='typed_state_families_and_explicit_source_volume_transport'
        assert sha(raw_read(HERE/'INITIAL_DISCOVERY_FROZEN.json'))==review['frozen_targets_sha256']
        assert sha(raw_read(HERE/'INITIALIZER_COMPOSITION_TARGETS.json'))==review['full_initializer_contract_sha256']
        assert review['first_algorithms_preserved'] and review['only_pinned_existing_implicit_width_qualification']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'INITIAL_DISCOVERY_STRATEGY_SOURCES.json' and sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'INITIAL_DISCOVERY_PROFILE.json')
        originals=read(HERE/'INITIAL_DISCOVERY_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        source=snapshot['PaperInitialDiscoveryMean']['source_utf8']
        assert 'dsimp only [succ] at massBound ⊢' in source
        assert 'fun (seed : PaperAffineHash.Seed width)' in source
        diagnostic=ROOT/review['elaboration_diagnostic_path']
        assert diagnostic==HERE/'evidence/initialdiscovery_06/compile_PaperInitialDiscoveryMean.log'
        assert sha(raw_read(diagnostic))==review['elaboration_diagnostic_sha256']
        assert 'omega could not prove' in raw_read(diagnostic).decode()
        return
    if card=='initialsearch' and 7<=attempt<=12:
        review=read(HERE/'INITIAL_SEARCH_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged'] and review['all_original_statement_and_algorithm_bytes_preserved']
        assert review['max_rec_depth_unchanged']==2048 and review['max_heartbeats_unchanged']==1000000
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='verified_client_abstraction_and_explicit_capacity_transport'
        assert sha(raw_read(HERE/'INITIAL_SEARCH_FROZEN.json'))==review['frozen_targets_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'INITIAL_SEARCH_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'INITIAL_SEARCH_PROFILE.json')
        originals=read(HERE/'INITIAL_SEARCH_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        source=snapshot['PaperInitialSearchMean']['source_utf8']
        assert 'attribute [local irreducible] PaperInitialSearchRun.program PaperBankProgram.meaning PaperBankProgram.run InitialSearch.search' in source
        assert 'change (firstRecords bank).length+32768*PaperInitialSearchFacts.volume graph V<2^(width-2) at bound' in source
        diagnostic=ROOT/review['elaboration_diagnostic_path']
        assert diagnostic==HERE/'evidence/initialsearch_06/compile_PaperInitialSearchMean.log'
        assert sha(raw_read(diagnostic))==review['elaboration_diagnostic_sha256']
        assert 'omega could not prove' in raw_read(diagnostic).decode() and '1000000' in raw_read(diagnostic).decode()
        return
    if card=='registrationmean' and 7<=attempt<=12:
        review=read(HERE/'REGISTRATION_MEAN_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged'] and review['all_original_statement_and_algorithm_bytes_preserved']
        assert review['max_rec_depth_unchanged']==2048 and review['max_heartbeats_unchanged']==1000000
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='sequential_semantic_rewrites_and_explicit_old_state_transport'
        assert sha(raw_read(HERE/'REGISTRATION_MEAN_FROZEN.json'))==review['frozen_targets_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'REGISTRATION_MEAN_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'REGISTRATION_MEAN_PROFILE.json')
        originals=read(HERE/'REGISTRATION_MEAN_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        assert 'rw [meaning_bind,answerEq,falseTracked]' in snapshot['PaperRegistrationEntry']['source_utf8']
        diagnostic=ROOT/review['elaboration_diagnostic_path']
        assert diagnostic==HERE/'evidence/registrationmean_06/compile_PaperRegistrationEntry.log'
        assert sha(raw_read(diagnostic))==review['elaboration_diagnostic_sha256']
        return
    if card=='cachejoin' and 7<=attempt<=12:
        review=read(HERE/'CACHE_JOIN_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged'] and review['all_original_statement_and_algorithm_bytes_preserved']
        assert review['max_rec_depth_unchanged']==2048 and review['max_heartbeats_unchanged']==1000000
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='typed_final_state_views_and_reply_transport'
        assert sha(raw_read(HERE/'CACHE_JOIN_FROZEN.json'))==review['frozen_targets_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'CACHE_JOIN_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'CACHE_JOIN_PROFILE.json')
        originals=read(HERE/'CACHE_JOIN_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        source=snapshot['PaperCacheJoinMean']['source_utf8']
        assert all('have '+name+' :' in source for name in ['normalizedDone','normalizedVisited','normalizedNext','finalBounds'])
        diagnostic=ROOT/review['elaboration_diagnostic_path']
        assert diagnostic==HERE/'evidence/cachejoin_06/compile_PaperCacheJoinMean.log'
        log=raw_read(diagnostic)
        assert sha(log)==review['elaboration_diagnostic_sha256'] and log.count(b'error:')==7
        return
    if card=='boundaryjoin' and 7<=attempt<=12:
        review=read(HERE/'BOUNDARY_JOIN_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged'] and review['all_original_statement_and_algorithm_bytes_preserved']
        assert review['max_rec_depth_unchanged']==2048 and review['max_heartbeats_unchanged']==1000000
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='local_phase_abstraction_with_explicit_result_transport'
        assert sha(raw_read(HERE/'BOUNDARY_JOIN_FROZEN.json'))==review['frozen_targets_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'BOUNDARY_JOIN_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'BOUNDARY_JOIN_PROFILE.json')
        originals=read(HERE/'BOUNDARY_JOIN_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        assert 'attribute [local irreducible] PaperActiveCore.rank PaperActiveStored.bucket PaperBoundaryProgram.run' in snapshot['PaperBoundaryJoinSource']['source_utf8']
        diagnostic=ROOT/review['elaboration_diagnostic_path']
        assert sha(raw_read(diagnostic))==review['elaboration_diagnostic_sha256']
        assert 'PaperActiveRead.read' in raw_read(diagnostic).decode() and 'boundary model: combined equality' in raw_read(diagnostic).decode()
        return
    if card=='cleanuptail' and 7<=attempt<=12:
        review=read(HERE/'CLEANUP_TAIL_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged'] and review['all_original_statement_and_algorithm_bytes_preserved']
        assert review['max_rec_depth_unchanged']==2048
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='opaque_source_projections_with_verified_dependency_diagnostics'
        assert sha(raw_read(HERE/'CLEANUP_TAIL_FROZEN.json'))==review['frozen_targets_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'CLEANUP_TAIL_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'CLEANUP_TAIL_PROFILE.json')
        originals=read(HERE/'CLEANUP_TAIL_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        return
    if card=='activejoin' and 7<=attempt<=12:
        review=read(HERE/'ACTIVE_JOIN_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged'] and review['all_original_statement_and_algorithm_bytes_preserved']
        assert review['max_rec_depth_unchanged']==2048
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='separate_returned_state_and_scalar_expectation_interfaces'
        assert sha(raw_read(HERE/'ACTIVE_JOIN_FROZEN.json'))==review['frozen_targets_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'ACTIVE_JOIN_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'ACTIVE_JOIN_PROFILE.json')
        originals=read(HERE/'ACTIVE_JOIN_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        return
    if card=='storedmean' and 7<=attempt<=12:
        review=read(HERE/'STORED_RESUME_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged'] and review['all_original_statement_and_algorithm_bytes_preserved']
        assert review['max_rec_depth_unchanged']==2048
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='normalized_paper_work_and_isolated_scalar_interfaces'
        assert sha(raw_read(HERE/'STORED_RESUME_FROZEN.json'))==review['frozen_targets_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'STORED_RESUME_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'STORED_RESUME_PROFILE.json')
        originals=read(HERE/'STORED_RESUME_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        return
    if card=='boundaryrepair' and 7<=attempt<=12:
        review=read(HERE/'BOUNDARY_REPAIR_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged'] and review['all_original_statement_and_algorithm_bytes_preserved']
        assert review['max_rec_depth_unchanged']==2048
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='opaque_phase_interfaces_for_numeric_composition'
        assert sha(raw_read(HERE/'BOUNDARY_REPAIR_FROZEN.json'))==review['frozen_targets_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'BOUNDARY_REPAIR_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'BOUNDARY_REPAIR_PROFILE.json')
        originals=read(HERE/'BOUNDARY_REPAIR_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        return
    if card=='boundaryquery' and 7<=attempt<=12:
        review=read(HERE/'BOUNDARY_QUERY_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged'] and review['all_original_algorithm_definition_bytes_preserved']
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='typed_phase_interfaces_and_induction_context_cleanup'
        assert sha(raw_read(HERE/'BOUNDARY_QUERY_FROZEN.json'))==review['frozen_targets_sha256']
        assert sha(raw_read(ROOT/review['namespace_repair_path']))==review['namespace_repair_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'BOUNDARY_QUERY_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'BOUNDARY_QUERY_PROFILE.json')
        originals=read(HERE/'BOUNDARY_QUERY_FROZEN.json')['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        return
    if card=='reclaimmean' and 7<=attempt<=12:
        review=read(HERE/'RECLAIM_MEAN_STRATEGY_REVIEW.json')
        assert review['card']==card and review['after_submission']==6
        assert review['next_approach_submissions']==[7,8,9,10,11,12]
        assert review['counter_reset'] is False and review['targets_weakened'] is False
        assert review['resource_caps_unchanged']
        assert review['original_driver_sha256']=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
        assert review['new_strategy_id']=='canonical_source_state_and_operation_cost_views'
        frozen=HERE/'RECLAIM_MEAN_FROZEN.json'
        assert sha(raw_read(frozen))==review['frozen_targets_sha256']
        assert len(review['terminal_failures'])==6
        for n,item in enumerate(review['terminal_failures'],1):
            out=HERE/'evidence'/f'{card}_{n:02d}'
            assert item['attempt']==n and read(out/'observation.json')['unit']['MainPID']=='0'
            assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
            assert read(out/'launch.json')['input_sha256']==item['input_sha256']
            assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']
        sources=ROOT/review['strategy_sources_path']
        assert sources==HERE/'RECLAIM_MEAN_STRATEGY_SOURCES.json'
        assert sha(raw_read(sources))==review['strategy_sources_sha256']
        profile=read(HERE/'RECLAIM_MEAN_PROFILE.json')
        originals=read(frozen)['algorithm_and_theorem_targets']
        snapshot=read(sources)['new_strategy_sources']
        assert set(snapshot)==set(profile['new_modules'])==set(originals)
        for module,item in snapshot.items():
            data=item['source_utf8'].encode('utf8')
            assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},declarations(data))
        return
    assert card=='suffixmean' and 7<=attempt<=12
    review=read(HERE/'SUFFIX_MEAN_STRATEGY_REVIEW.json')
    assert review['after_submission']==6 and review['next_approach_submissions']==[7,8,9,10,11,12]
    assert review['counter_reset'] is False and review['targets_weakened'] is False
    assert sha(raw_read(HERE/'SUFFIX_MEAN_FROZEN.json'))==review['frozen_targets_sha256']
    assert review['new_strategy_id']=='whole_component_diagnostics_and_explicit_state_normalization'
    assert len(review['terminal_failures'])==6
    for n,item in enumerate(review['terminal_failures'],1):
        out=HERE/'evidence'/f'suffixmean_{n:02d}'
        assert read(out/'observation.json')['unit']['MainPID']=='0'
        assert sha(raw_read(out/'failure.json'))==item['failure_sha256']
        assert read(out/'launch.json')['input_sha256']==item['input_sha256']
        assert sha(raw_read(out/'sources.json'))==item['source_manifest_sha256']


def accepted(out,profile):
    result=read(out/'result.json')
    assert result['status']=='passed_source_bound_types_axioms_imported_kernel'
    assert result['toolchain']=='leanprover/lean4:v4.35.0-rc3'
    assert len(result['modules'])==profile['expected_modules']
    assert len(result['theorem_names'])==profile['expected_declarations']
    assert result['kernel']['fresh'] and result['kernel']['includes_imports'] and result['kernel']['status']=='passed'
    return result


def snapshot(card,n):
    out=HERE/'evidence'/f'{card}_{n:02d}'
    manifest=read(out/'sources.json')
    archive=out/'sources.zip'
    baseline=archive if archive.exists() else HERE/'evidence'/f'{card}_01/sources.zip'
    with zipfile.ZipFile(baseline) as z:
        sources={k:z.read('source/'+k+'.lean') for k in manifest['sources']}
    if not archive.exists():
        for module,item in read(out/'source_changes.json')['changed_sources'].items():
            data=item['source_utf8'].encode()
            assert sha(data)==item['sha256']
            sources[module]=data
    for module,item in manifest['sources'].items():
        assert sha(sources[module])==item['sha256'],(n,module)
    return sources


def declarations(data):
    source=data.decode().replace('\r\n','\n')
    matches=list(re.finditer(r'^(theorem|def|structure)\s+(«[^»]+»|\w+)(?=\s|[:({])',source,re.M))
    result={}
    for i,match in enumerate(matches):
        text=source[match.start():matches[i+1].start() if i+1<len(matches) else source.rfind('\nend ')]
        if match[1]=='theorem':
            text=text[:proof_assignment(text)]
        result[match[2].removeprefix('«').removesuffix('»')]=(match[1],text.rstrip())
    return result


def proof_assignment(text):
    """Find the outer proof assignment, including types with record literals."""
    depth=comment=0
    quoted=False
    i=0
    while i<len(text):
        pair=text[i:i+2]
        if comment:
            if pair=='/-':comment+=1;i+=2;continue
            if pair=='-/':comment-=1;i+=2;continue
            i+=1;continue
        if quoted:
            if text[i]=='\\':i+=2;continue
            if text[i]=='"':quoted=False
            i+=1;continue
        if pair=='--':
            end=text.find('\n',i);i=len(text) if end<0 else end+1;continue
        if pair=='/-':comment=1;i+=2;continue
        if text[i]=='"':quoted=True;i+=1;continue
        if text[i] in '([{⟨':depth+=1
        if text[i] in ')]}⟩':depth-=1;assert depth>=0
        if pair==':=' and depth==0:
            prefix=text[text.rfind('\n',0,i)+1:i]
            if not prefix.lstrip().startswith('let '):return i
        i+=1
    raise AssertionError('missing outer theorem proof assignment')


def privacy():
    spec=importlib.util.spec_from_file_location('private_guard',ROOT/'rfg_enum/formal/scripts/check_private_manuscripts.py')
    guard=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    report=guard.inspect(ROOT)
    bfs=[v for v in report['violations'] if v['path'].startswith(('bfs/','bfs_paper/'))]
    assert not bfs
    return report,bfs,[v for v in report['violations'] if v not in bfs]


def compare_declarations(profile,module,before,after):
    """Keep exact declarations; disclose a pinned failed-draft layout repair."""
    expected=dict(before)
    for name in profile.get('required_implicit_parameter_repairs',[]):
        assert profile['card']=='initialdiscovery' and name=='INITIAL_DISCOVERY_WIDTH_QUALIFICATION_REPAIR.json'
        repair=read(HERE/name)
        assert repair['card']==profile['card'] and repair['kind']=='explicit_existing_implicit_width'
        assert repair['module']=='PaperInitialDiscoverySeed' and repair['declaration']=='correct_mean'
        assert not repair['algorithm_definitions_changed'] and not repair['intended_mathematical_target_changed']
        assert repair['old_header_was_not_elaborated'] and repair['fresh_final_type_axiom_kernel_audit_required']
        log=raw_read(ROOT/repair['failed_log'])
        assert sha(log)==repair['failed_log_sha256'] and 'Failed to infer type of binder' in log.decode()
        assert "don't know how to synthesize implicit argument `width`" in log.decode()
        assert read(HERE/'evidence/initialdiscovery_04/launch.json')['input_sha256']==repair['failed_input_sha256']
        assert read(HERE/'evidence/initialdiscovery_01/launch.json')['input_sha256']==repair['first_input_sha256']
        if module!=repair['module']:
            continue
        old,new=repair['before'],repair['after']
        assert before['correct_mean']==('theorem',old)
        assert sha(old.encode())==repair['before_sha256'] and sha(new.encode())==repair['after_sha256']
        assert old.count('execute bits r fresh seed')==2
        assert new==old.replace('execute bits r fresh seed','execute (width:=width) bits r fresh seed')
        assert after['correct_mean'] in [('theorem',old),('theorem',new)]
        expected['correct_mean']=after['correct_mean']
    for name in profile.get('required_algorithm_layout_repairs',[]):
        path=HERE/name
        assert profile['card']=='cleanuptail' and path==HERE/'CLEANUP_TAIL_ALGORITHM_LAYOUT_REPAIR.json'
        repair=read(path)
        assert repair['card']=='cleanuptail' and repair['module']=='PaperCleanupTailMean' and repair['declaration']=='run'
        assert repair['kind']=='failed_record_update_layout' and repair['whitespace_only']
        assert repair['mathematical_statements_changed'] is False and repair['fresh_final_type_axiom_kernel_audit_required']
        log=raw_read(ROOT/repair['failed_log'])
        assert sha(log)==repair['failed_log_sha256'] and "PaperCleanupTailMean.lean:23:85: error: unexpected identifier; expected '}'" in log.decode()
        assert read(HERE/'evidence/cleanuptail_08/launch.json')['input_sha256']==repair['failed_input_sha256']
        assert read(HERE/'evidence/cleanuptail_01/launch.json')['input_sha256']==repair['first_input_sha256']
        if module!=repair['module']:
            continue
        old,new=repair['before_definition'],repair['after_definition']
        assert before['run']==('def',old) and sha(old.encode())==repair['before_sha256'] and sha(new.encode())==repair['after_sha256']
        original='⟨(buckets.value.1,{old with tree := cleaned.value.tree,position := cleared.value.2,\n      banks := '
        corrected='⟨(buckets.value.1,{old with\n      tree := cleaned.value.tree,\n      position := cleared.value.2,\n      banks := '
        assert old.count(original)==1 and new==old.replace(original,corrected)
        assert ''.join(old.split())==''.join(new.split()) and old!=new
        assert after['run'] in [('def',old),('def',new)]
        expected['run']=after['run']
    for name in profile.get('required_namespace_qualification_repairs',[]):
        path=HERE/name
        assert path.parent==HERE and path.name==name
        repair=read(path)
        assert profile['card']==repair['card']=='boundaryquery'
        assert repair['kind']=='required_namespace_qualification'
        assert repair['module']=='PaperBoundaryQueryMean' and repair['declaration']=='recorded_source'
        assert repair['identifier']=='slots' and repair['qualification']=='CertificateHeap.slots'
        assert repair['mathematical_target_changed'] is False and repair['fresh_final_type_axiom_kernel_audit_required']
        failure=raw_read(ROOT/repair['failed_log'])
        assert sha(failure)==repair['failed_log_sha256']
        assert 'Application type mismatch' in failure.decode() and 'slots fragment' in failure.decode()
        assert read(HERE/'evidence/boundaryquery_05/launch.json')['input_sha256']==repair['failed_input_sha256']
        assert read(HERE/'evidence/boundaryquery_01/launch.json')['input_sha256']==repair['first_input_sha256']
        if module!=repair['module']:
            continue
        decl=repair['declaration'];old=repair['before'];new=repair['after']
        assert before[decl]==('theorem',old)
        assert sha(old.encode())==repair['before_sha256'] and sha(new.encode())==repair['after_sha256']
        assert old.count(',slots fragment)')==1 and new==old.replace(',slots fragment)',',CertificateHeap.slots fragment)')
        assert after[decl] in [('theorem',old),('theorem',new)]
        expected[decl]=after[decl]
    for name in profile.get('required_structure_binder_repairs',[]):
        path=HERE/name
        assert path.parent==HERE and path.name==name
        repair=read(path)
        assert profile['card']=='suffixmean' and repair['module']=='PaperFirstHitSuffixState'
        assert repair['declaration']=='Post' and repair['kind']=='shadowed_structure_parameter'
        assert read(HERE/'evidence/suffixmean_01/launch.json')['input_sha256']==repair['failed_input_sha256']
        log=raw_read(ROOT/repair['failed_log'])
        assert sha(log)==repair['failed_log_sha256']
        assert 'PaperRowWordModel.native graph' in log.decode() and 'of sort `Prop`' in log.decode()
        if module!=repair['module']:
            continue
        old,new=repair['before'],repair['after']
        assert before['Post']==('structure',old)
        assert sha(old.encode())==repair['before_sha256'] and sha(new.encode())==repair['after_sha256']
        assert new==old.replace('(graph : CircularIndex.State Nat Nat)','(logicalGraph : CircularIndex.State Nat Nat)').replace(
            'PaperRowWordModel.native graph','PaperRowWordModel.native logicalGraph') and old!=new
        assert after['Post'] in [('structure',old),('structure',new)]
        expected['Post']=after['Post']
    for name in profile.get('statement_layout_repairs',[]):
        path=HERE/name
        assert path.parent==HERE and path.name==name
        repair=read(path)
        assert repair['whitespace_only'] and repair['fresh_final_type_axiom_kernel_audit_required']
        failure=ROOT/repair['failed_first_audit']
        assert sha(failure.read_bytes())==repair['failed_first_audit_sha256']
        assert 'unexpected identifier' in read(failure)['diagnostics']
        assert read(HERE/'evidence'/f"{profile['card']}_01"/'launch.json')['input_sha256']==repair['first_input_sha256']
        if repair['module']!=module:
            continue
        decl=repair['declaration']
        old=repair['before_statement'];new=repair['after_statement']
        assert before[decl]==('theorem',old)
        assert sha(old.encode())==repair['before_statement_sha256']
        assert sha(new.encode())==repair['after_statement_sha256']
        assert old!=new and ''.join(old.split())==''.join(new.split())
        assert after[decl] in [('theorem',old),('theorem',new)]
        expected[decl]=after[decl]
    for name in profile.get('algorithm_identifier_spelling_repairs',[]):
        path=HERE/name
        assert path.parent==HERE and path.name==name
        repair=read(path)
        assert repair['kind']=='quoted_reserved_identifier' and repair['identifier']=='prefix'
        assert repair['spelling']=='«prefix»' and repair['fresh_final_type_axiom_kernel_audit_required']
        failure=ROOT/repair['failed_audit']
        assert sha(raw_read(failure))==repair['failed_audit_sha256']
        assert "unexpected token 'prefix'; expected identifier" in read(failure)['diagnostics']
        source_card=repair.get('source_card',profile['card'])
        assert source_card=='firsthitrow'
        assert read(HERE/'evidence'/f'{source_card}_01'/'launch.json')['input_sha256']==repair['first_input_sha256']
        if repair['module']!=module:
            continue
        assert {change['declaration'] for change in repair['changes']}=={'prefix','guard'}
        for change in repair['changes']:
            decl=change['declaration'];old=change['before_definition'];new=change['after_definition']
            assert before[decl] in [('def',old),('def',new)]
            assert sha(old.encode())==change['before_sha256'] and sha(new.encode())==change['after_sha256']
            assert old!=new and new.replace('«prefix»','prefix')==old
            assert after[decl] in [('def',old),('def',new)]
            expected[decl]=after[decl]
    for name in profile.get('required_quoted_identifier_repairs',[]):
        path=HERE/name
        assert path.parent==HERE and path.name==name
        repair=read(path)
        if profile['card']=='registrationbatch':
            assert name=='REGISTRATION_BATCH_QUOTED_IDENTIFIER_REPAIR.json'
            assert repair['kind']=='required_quoted_identifier_declarations'
            assert repair['module']=='PaperRegistrationBatchSource' and repair['identifier']=='universe'
            assert repair['spelling']=='«universe»' and repair['fresh_final_type_axiom_kernel_audit_required']
            assert repair['first_input_sha256']==read(HERE/'evidence/registrationbatch_01/launch.json')['input_sha256']
            failure=ROOT/repair['failed_log']
            assert sha(raw_read(failure))==repair['failed_log_sha256']
            assert "unexpected token 'universe'; expected identifier" in raw_read(failure).decode()
            if module!=repair['module']:
                continue
            assert {c['declaration'] for c in repair['changes']}=={'universe','correct','universe_history'}
            for change in repair['changes']:
                decl=change['declaration'];kind=change['declaration_kind'];old=change['before'];new=change['after']
                assert kind==('def' if decl=='universe' else 'theorem')
                assert before[decl]==(kind,old)
                assert sha(old.encode())==change['before_sha256'] and sha(new.encode())==change['after_sha256']
                assert new==re.sub(r'(?<![\w.])universe\b','«universe»',old) and new!=old
                assert after[decl] in [(kind,old),(kind,new)]
                expected[decl]=after[decl]
            continue
        assert profile['card']=='historymath' and repair['kind']=='required_quoted_identifier_declarations'
        assert repair['module']=='PaperStoredHistory' and repair['identifier']=='initialize' and repair['spelling']=='«initialize»'
        failure=ROOT/repair['failed_log']
        assert sha(raw_read(failure))==repair['failed_log_sha256']
        assert "unexpected token 'initialize'; expected identifier" in raw_read(failure).decode()
        assert read(HERE/'evidence/historymath_03/launch.json')['input_sha256']==repair['failed_input_sha256']
        assert read(HERE/'evidence/historymath_01/launch.json')['input_sha256']==repair['first_input_sha256']
        if module!=repair['module']:
            continue
        assert {c['declaration'] for c in repair['changes']}=={'initialize','initialized_run'}
        for change in repair['changes']:
            decl=change['declaration'];kind=change['declaration_kind'];old=change['before'];new=change['after']
            assert kind==('def' if decl=='initialize' else 'theorem')
            assert before[decl]==(kind,old)
            assert sha(old.encode())==change['before_sha256'] and sha(new.encode())==change['after_sha256']
            assert old!=new and new.replace('«initialize»','initialize')==old
            assert after[decl] in [(kind,old),(kind,new)]
            expected[decl]=after[decl]
    assert after==expected,module


def workspace(out,profile,attempt,limits,profile_path):
    result=accepted(out,profile)
    parent=HERE/'evidence'/profile['parent']
    previous=read(parent/'sources.json')
    for module,item in previous['sources'].items():
        assert sha((HERE/item['path']).read_bytes())==item['sha256'],module
    contract_submission=profile.get('first_complete_contract_submission',1)
    if contract_submission!=1:
        assert profile['card']=='initializerjoin' and contract_submission==10
        from math_round import check_initializer_target
        check_initializer_target(read(HERE/'INITIALIZER_JOIN_PROFILE.json'))
    first=snapshot(profile['card'],contract_submission)
    originals={m:declarations(first[m]) for m in profile['new_modules']}
    count=sum(sum(kind=='theorem' for kind,_ in ds.values()) for ds in originals.values())
    assert count==profile['new_declarations']
    recoveries=[]
    for n in range(1,attempt+1):
        sources=snapshot(profile['card'],n)
        if n>=contract_submission:
            for module in profile['new_modules']:
                compare_declarations(profile,module,originals[module],declarations(sources[module]))
        else:
            # Early initializer diagnostics introduced helpers incrementally.
            # They are not passes. The pre-helper algorithm remains exact in
            # every input; every source byte is still recovered and hashed.
            assert profile['card']=='initializerjoin'
            before=declarations(raw_read(HERE/'evidence/initializerjoin_00/PaperInitializerMean.lean'))
            current=declarations(sources['PaperInitializerMean'])
            assert all(current.get(name)==value for name,value in before.items())
        launch=read(HERE/'evidence'/f"{profile['card']}_{n:02d}"/'launch.json')
        recoveries.append(dict(attempt=n,all_source_bytes_recoverable=True,input_sha256=launch['input_sha256']))
    for module,item in read(out/'sources.json')['sources'].items():
        assert sha((HERE/item['path']).read_bytes())==item['sha256']==result['source_sha256'][module]
    print(json.dumps(dict(source_recovery_and_unchanged_statements_passed=True)),flush=True)
    prior={x['path']:x for x in read(parent/'workspace_checks.json')['archives']}
    inventory=[]
    archives=[]
    manuscript_paths=[]
    suffixes={'.tex','.bib','.bbl','.pdf','.doc','.docx','.odt'}
    for folder,dirs,files in os.walk(ROOT/'bfs'):
        for name in files:
            path=Path(folder)/name
            relative=path.relative_to(ROOT).as_posix()
            if path.suffix.lower() in suffixes:
                manuscript_paths.append(relative)
            if path.suffix.lower()=='.lean':
                data=path.read_bytes()
                lines=len(data.splitlines())
                assert lines<=10000,(relative,lines)
                inventory.append(dict(path=relative,lines=lines,sha256=sha(data)))
            if path.suffix.lower()=='.zip':
                digest=sha(path.read_bytes())
                if relative in prior and prior[relative]['sha256']==digest:
                    archives.append(prior[relative])
                    continue
                largest=None
                count=0
                with zipfile.ZipFile(path) as archive:
                    for member in archive.infolist():
                        assert Path(member.filename).suffix.lower() not in suffixes,(relative,member.filename)
                        if member.filename.lower().endswith('.lean'):
                            lines=len(archive.read(member).splitlines())
                            assert lines<=10000
                            count+=1
                            if largest is None or lines>largest['lines']:
                                largest=dict(member=member.filename,lines=lines)
                archives.append(dict(path=relative,sha256=digest,lean_members=count,largest_lean=largest))
    assert not manuscript_paths
    report,bfs,other=privacy()
    for path,digest in profile['private_manuscript_sha256'].items():
        assert sha((ROOT/path).read_bytes())==digest
    assert (HERE/'claim_closures.json').read_bytes()==git('show','HEAD:bfs/formal/paper/claim_closures.json')
    inventory.sort(key=lambda x:x['path'])
    largest=max(inventory,key=lambda x:x['lines'])
    record=dict(scope='BFS only; no whole-monorepo readiness.',profile=profile_path.relative_to(ROOT).as_posix(),profile_sha256=sha(profile_path.read_bytes()),physical_lean_files=len(inventory),largest_physical_lean=largest,physical_source_inventory_sha256=sha(json.dumps(inventory,sort_keys=True).encode()),line_cap=10000,oversized_lean_files=[],archives=sorted(archives,key=lambda x:x['path']),unchanged_archives_reused_by_exact_hash=sum(x['path'] in prior and x['sha256']==prior[x['path']]['sha256'] for x in archives),manuscript_path_guard=report,bfs_manuscript_path_findings=bfs,other_project_manuscript_findings=other,prospective_BFS_manuscript_path_findings=manuscript_paths,private_manuscript_hashes_preserved=True,previous_module_count=len(previous['sources']),previous_module_source_bytes_unchanged=True,whole_claim_registry_unchanged=True,attempt_source_recovery=recoveries,original_new_declarations=profile['new_declarations'],all_original_theorem_statements_and_algorithm_definitions_preserved=True,resource_limits=limits,whole_monorepo_ready=False)
    if profile.get('required_algorithm_layout_repairs'):
        record.update(required_algorithm_layout_repairs=profile['required_algorithm_layout_repairs'],
            original_algorithm_text_bytes_unchanged=False,
            original_algorithm_tokens_preserved=True,
            all_original_theorem_statement_bytes_preserved=True,
            failed_first_source_still_frozen=True)
    if profile.get('required_namespace_qualification_repairs'):
        record.update(required_namespace_qualification_repairs=profile['required_namespace_qualification_repairs'],
            first_draft_statement_text_bytes_unchanged=False,
            only_required_constant_namespace_qualification_changed=True,
            all_original_algorithm_definition_text_preserved=True,
            failed_first_source_still_frozen=True)
    if profile.get('statement_layout_repairs'):
        record.update(statement_layout_repairs=profile['statement_layout_repairs'],
            first_draft_statement_text_bytes_unchanged=False,
            all_original_theorem_statement_tokens_preserved=True,
            all_original_algorithm_definition_text_preserved=True,
            failed_first_source_still_frozen=True)
    if profile.get('algorithm_identifier_spelling_repairs'):
        record.update(algorithm_identifier_spelling_repairs=profile['algorithm_identifier_spelling_repairs'],
            first_draft_algorithm_definition_text_bytes_unchanged=False,
            only_required_reserved_identifier_quotes_changed=True,
            all_original_theorem_statement_text_preserved=True,
            all_algorithm_definitions_preserved_modulo_quoted_identifier_spelling=True,
            failed_first_source_still_frozen=True)
    if profile.get('required_quoted_identifier_repairs'):
        record.update(required_quoted_identifier_repairs=profile['required_quoted_identifier_repairs'],
            first_draft_statement_and_algorithm_text_bytes_unchanged=False,
            only_pinned_required_identifier_quotes_changed=True,
            all_mathematical_statements_and_algorithm_bodies_preserved=True)
    if profile.get('required_structure_binder_repairs'):
        record.update(required_structure_binder_repairs=profile['required_structure_binder_repairs'],
            first_draft_structure_text_bytes_unchanged=False,
            only_pinned_shadowed_structure_parameter_renamed=True,
            all_original_theorem_statements_and_algorithm_definitions_preserved=True)
    if profile.get('required_implicit_parameter_repairs'):
        record.update(required_implicit_parameter_repairs=profile['required_implicit_parameter_repairs'],
            original_theorem_statement_text_bytes_unchanged=False,original_algorithm_definition_text_preserved=True,
            only_existing_implicit_width_was_qualified=True,failed_first_source_still_frozen=True)
    write(out/'workspace_checks.json',record)
    write(HERE/'workspace_checks.json',{k:v for k,v in record.items() if k!='archives'})
    print(json.dumps(dict(workspace_passed=True,physical_lean_files=len(inventory),largest_lean=largest,archives=len(archives),bfs_privacy_findings=len(bfs),other_project_findings=len(other))))


def retire(out,profile,attempt):
    accepted(out,profile)
    assert read(out/'workspace_checks.json')['all_original_theorem_statements_and_algorithm_definitions_preserved']
    import remote_audit
    jobs=[]
    for n in range(1,attempt):
        previous=HERE/'evidence'/f"{profile['card']}_{n:02d}"
        launch=read(previous/'launch.json')
        assert (previous/'failure.json').exists() and read(previous/'observation.json')['unit']['MainPID']=='0'
        jobs.append(dict(folder=launch['folder'],unit=launch['unit'],sha256=launch['input_sha256']))
    stage=profile.get('remote_folder_stage','s01')
    assert stage in {'s01','s03'} or (stage=='s04' and profile['card'] in {'suffixmean','entrymean','headmean','fringemean','leafmean','reclaimmean','preparemean','boundaryquery','boundaryrepair','deferredmean','storedmean','activejoin','cleanuptail','boundaryjoin','cachejoin','historytime','registrationmean','registrationbatch','initialsearch','initialdiscovery'})
    code='''from pathlib import Path
import hashlib,json,re,subprocess
out=[]
for job in JOBS:
 p=Path(job['folder']);assert p.parent==Path.home() and not p.is_symlink() and re.fullmatch('codex-bfs-paper-[0-9]{8}-'+STAGE+'-'+CARD+'-[0-9]{2}',p.name)
 assert job['unit']==p.name+'.service'
 state=subprocess.check_output(['systemctl','--user','show',job['unit'],'--property=MainPID','--property=ActiveState'],text=True)
 assert 'MainPID=0' in state and ('ActiveState=failed' in state or 'ActiveState=inactive' in state)
 assert (p/'failure.json').is_file() and hashlib.sha256((p/'input.zip').read_bytes()).hexdigest()==job['sha256']
 objects=[f for f in (p/'build').rglob('*') if f.is_file() and f.name.endswith(('.olean','.olean.private','.olean.server'))] if (p/'build').is_dir() else [];total=0
 for f in objects:
  assert not f.is_symlink() and p in f.resolve().parents;total+=f.stat().st_size;f.unlink()
 out.append(dict(folder=str(p),removed_object_files=len(objects),removed_object_bytes=total,source_inputs_logs_preserved=True))
print(json.dumps(dict(jobs=out,accepted_caches_preserved=True)))
'''.replace('JOBS',repr(jobs)).replace('CARD',repr(profile['card'])).replace('STAGE',repr(stage))
    result=remote_audit.remote(code)
    write(out/'failed_remote_cache_retirement.json',result)
    print(json.dumps(result))


def check_git_sources(out,profile,mode):
    accepted(out,profile)
    revision=':' if mode=='staged' else 'HEAD:'
    manifest=read(out/'sources.json')
    proc=subprocess.Popen(['git','cat-file','--batch'],cwd=ROOT,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    try:
        for module,item in manifest['sources'].items():
            path=(HERE/item['path']).relative_to(ROOT).as_posix()
            proc.stdin.write((revision+path+'\n').encode());proc.stdin.flush()
            header=proc.stdout.readline().split()
            assert len(header)==3 and header[1]==b'blob',(path,header)
            data=proc.stdout.read(int(header[2]));assert proc.stdout.read(1)==b'\n'
            assert sha(data)==item['sha256'],path
    finally:
        proc.stdin.close();proc.stdout.close();assert proc.wait(timeout=20)==0
    if mode=='staged':
        assert all(p.startswith(b'bfs/') for p in git('diff','--cached','--name-only','-z').split(b'\0') if p)
        print(json.dumps(dict(staged_proof_sources_match_passing_audit=len(manifest['sources']),BFS_only_staged=True)))
        return
    assert not git('status','--porcelain','--','bfs')
    assert all(p.startswith(b'bfs/') for p in git('diff-tree','--no-commit-id','--name-only','-r','-z','HEAD').split(b'\0') if p)
    size=0
    files=0
    for entry in git('ls-tree','-r','-l','-z','HEAD','--','bfs').split(b'\0'):
        if entry:
            header,path=entry.split(b'\t',1);size+=int(header.split()[3]);files+=1
    report,bfs,other=privacy()
    result=dict(commit=git('rev-parse','HEAD').decode().strip(),BFS_clean=True,committed_BFS_bytes=size,committed_BFS_MiB=size/1048576,committed_BFS_files=files,proof_sources_match_passing_audit=len(manifest['sources']),bfs_privacy_findings=bfs,other_project_privacy_findings=other,largest_Lean=read(out/'workspace_checks.json')['largest_physical_lean'],whole_claim_closures=len(read(HERE/'claim_closures.json')['claims']),whole_monorepo_ready=False)
    write(ROOT/'tmp'/f"bfs_{profile['card']}_postcommit.json",result)
    print(json.dumps(result))


def history_plan(out,profile,attempt):
    """Inventory terminal middle-attempt metadata; verify/prune stay separate."""
    accepted(out,profile)
    assert read(out/'workspace_checks.json')['all_original_theorem_statements_and_algorithm_definitions_preserved']
    if attempt<=2:
        print(json.dumps(dict(middle_attempt_retirement_needed=False)))
        return
    from archive_history import protected
    segment=f"{profile['card']}-{attempt:02d}"
    target=HERE.parent/'history/segments'/f'{segment}.index.json'
    assert not target.exists()
    folders=[HERE/'evidence'/f"{profile['card']}_{n:02d}" for n in range(2,attempt)]
    listing=git('ls-tree','-r','-z','HEAD','--',*[p.relative_to(ROOT).as_posix() for p in folders])
    blobs={}
    for row in listing.split(b'\0'):
        if row:
            header,path=row.split(b'\t',1)
            mode,kind,oid=header.decode().split()
            assert kind=='blob' and mode=='100644'
            if not path.decode().endswith('.lean'):
                blobs[path.decode()]=oid
    files={}
    retained_diagnostic_sources=set()
    for folder in folders:
        assert read(folder/'observation.json')['unit']['MainPID']=='0' and (folder/'failure.json').is_file()
        for path in folder.iterdir():
            if path.is_file() and path.suffix=='.lean':
                retained_diagnostic_sources.add(path)
                continue
            protected(path)
            assert path.is_file(),path
            if path.name=='sources.zip':
                # A failed full audit may have an extra input freeze. Retire
                # only its exact launch-pinned duplicate through Git; first
                # and final freezes and every physical Lean file stay put.
                launch=read(folder/'launch.json')
                manifest=read(folder/'sources.json')
                assert sha(path.read_bytes())==launch['input_sha256']
                with zipfile.ZipFile(path) as archive:
                    assert set(archive.namelist())=={'sources.json'}|{'source/'+m+'.lean' for m in manifest['sources']}
                    assert json.loads(archive.read('sources.json'))==manifest
                number=int(folder.name.rsplit('_',1)[1])
                assert len(snapshot(profile['card'],number))==profile['expected_modules']
            else:
                assert path.suffix in {'.json','.log'},path
            relative=path.relative_to(ROOT).as_posix()
            files[relative]=dict(git_blob=blobs[relative],size=path.stat().st_size,sha256=sha(path.read_bytes()))
    assert set(files)==set(blobs)
    frozen=read(out/'sources.json')
    retained_paths={HERE/item['path'] for item in frozen['sources'].values()}
    retained_paths|=retained_diagnostic_sources
    retained_paths|={out/name for name in ['PaperAudit.lean','PaperTypes.lean','PaperAxioms.lean','sources.zip','result.json','workspace_checks.json']}
    retained_paths|={HERE/'evidence'/f"{profile['card']}_01"/name for name in ['sources.zip','sources.json']}
    retained={p.relative_to(ROOT).as_posix():dict(size=p.stat().st_size,sha256=sha(p.read_bytes())) for p in sorted(retained_paths)}
    before_files=before_bytes=0
    for folder,dirs,names in os.walk(ROOT/'bfs'):
        for name in names:
            path=Path(folder)/name
            before_files+=1
            before_bytes+=path.stat().st_size
    record=dict(schema_version=1,repository_root='.',created_date=date.today().isoformat(),
        scope='Only terminal middle-attempt BFS JSON/log metadata, exact source deltas and launch-pinned duplicate source-input ZIPs. All physical Lean proof/audit files, accepted evidence and first/final source freezes stay physical.',
        recovery_commit=git('rev-parse','HEAD').decode().strip(),recovery_tag=None,files=files,retained_worktree=retained,
        before=dict(files=before_files,bytes=before_bytes),archive=dict(files=len(files),bytes=sum(x['size'] for x in files.values())),
        retained_active_run_directories=[f"bfs/formal/paper/evidence/{profile['card']}_01",out.relative_to(ROOT).as_posix()],
        proof_goal_resumed=False,verification_claims_changed=False,git_history_rewritten=False)
    write(target,record)
    print(json.dumps(dict(segment=segment,index=target.relative_to(ROOT).as_posix(),retired_non_Lean_files=len(files),retired_bytes=record['archive']['bytes'])))


def history_recovery(out,profile,attempt):
    accepted(out,profile)
    target=HERE.parent/'history/segments'/f"{profile['card']}-{attempt:02d}.index.json"
    index=read(target)
    for path,item in index['files'].items():
        if Path(path).suffix=='.zip':
            archived=ROOT/path
            assert archived.name=='sources.zip'
            assert archived.parent.name in {f"{profile['card']}_{n:02d}" for n in range(2,attempt)}
            assert item['sha256']==read(archived.parent/'launch.json')['input_sha256']
        else:
            assert Path(path).suffix in {'.json','.log'}
    assert not any(os.path.exists(ROOT/p) for p in index['files'])
    first=snapshot(profile['card'],1)
    recoveries=[]
    for n in range(1,attempt+1):
        sources=snapshot(profile['card'],n)
        assert len(sources)==profile['expected_modules']
        for module in profile['new_modules']:
            compare_declarations(profile,module,declarations(first[module]),declarations(sources[module]))
        recoveries.append(dict(attempt=n,recovered_exact_source_modules=len(sources)))
    workspace_record=read(out/'workspace_checks.json')
    count=sum(name.endswith('.lean') for folder,dirs,names in os.walk(ROOT/'bfs') for name in names)
    assert count==workspace_record['physical_lean_files']
    record=dict(status='passed_exact_middle_attempt_Git_recovery_after_prune',attempts=recoveries,
        all_original_new_statements_and_algorithms_preserved=True,all_physical_Lean_sources_retained=True,
        physical_lean_files=count,largest_Lean=workspace_record['largest_physical_lean'],
        source_cap_receipt=(out/'workspace_checks.json').relative_to(ROOT).as_posix(),
        source_cap_receipt_sha256=sha((out/'workspace_checks.json').read_bytes()),
        retired_only_non_Lean_files=len(index['files']),first_and_final_source_freezes_still_physical=True,
        retired_index_sha256=sha(target.read_bytes()),whole_monorepo_ready=False)
    if profile.get('required_algorithm_layout_repairs'):
        record.update(required_algorithm_layout_repairs=profile['required_algorithm_layout_repairs'],
            original_algorithm_text_bytes_unchanged=False,
            original_algorithm_tokens_preserved=True,
            all_original_theorem_statement_bytes_preserved=True,
            failed_first_source_still_frozen=True)
    if profile.get('required_namespace_qualification_repairs'):
        record.update(required_namespace_qualification_repairs=profile['required_namespace_qualification_repairs'],
            first_draft_statement_text_bytes_unchanged=False,
            only_required_constant_namespace_qualification_changed=True,
            all_original_algorithm_definition_text_preserved=True,
            failed_first_source_still_frozen=True)
    if profile.get('statement_layout_repairs'):
        record.update(statement_layout_repairs=profile['statement_layout_repairs'],
            first_draft_statement_text_bytes_unchanged=False,
            all_original_theorem_statement_tokens_preserved=True,
            all_original_algorithm_definition_text_preserved=True)
    if profile.get('algorithm_identifier_spelling_repairs'):
        record.update(algorithm_identifier_spelling_repairs=profile['algorithm_identifier_spelling_repairs'],
            first_draft_algorithm_definition_text_bytes_unchanged=False,
            only_required_reserved_identifier_quotes_changed=True,
            all_original_theorem_statement_text_preserved=True,
            all_algorithm_definitions_preserved_modulo_quoted_identifier_spelling=True,
            failed_first_source_still_frozen=True)
    if profile.get('required_quoted_identifier_repairs'):
        record.update(required_quoted_identifier_repairs=profile['required_quoted_identifier_repairs'],
            first_draft_statement_and_algorithm_text_bytes_unchanged=False,
            only_pinned_required_identifier_quotes_changed=True,
            all_mathematical_statements_and_algorithm_bodies_preserved=True)
    if profile.get('required_structure_binder_repairs'):
        record.update(required_structure_binder_repairs=profile['required_structure_binder_repairs'],
            first_draft_structure_text_bytes_unchanged=False,
            only_pinned_shadowed_structure_parameter_renamed=True,
            all_original_theorem_statements_and_algorithm_definitions_preserved=True)
    if profile.get('required_implicit_parameter_repairs'):
        record.update(required_implicit_parameter_repairs=profile['required_implicit_parameter_repairs'],
            original_theorem_statement_text_bytes_unchanged=False,original_algorithm_definition_text_preserved=True,
            only_existing_implicit_width_was_qualified=True,failed_first_source_still_frozen=True)
    write(target.with_name(target.name.replace('.index.json','.sources.json')),record)
    print(json.dumps(record))


def main():
    limits=require_memory_budget(history=False)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['workspace','retire','staged','postcommit','history_plan','history_recovery'])
    parser.add_argument('--profile',type=Path,required=True)
    parser.add_argument('--attempt',type=int,required=True)
    args=parser.parse_args()
    profile_path=args.profile.resolve()
    assert HERE in profile_path.parents
    profile=read(profile_path)
    history=None
    if args.mode in {'history_recovery','postcommit','staged'}:
        # Reuse the existing verified, read-only Git view instead of parsing
        # the full immutable index for each retired JSON/log read. Every blob
        # is still streamed and checked for its complete size and SHA-256.
        from evidence_storage import activate_history
        history=activate_history()
    check_reviewed_attempt(profile['card'],args.attempt)
    if history is not None and args.mode in {'postcommit','staged'}:
        history.close()
    assert re.fullmatch('[a-z0-9]+',profile['card'])
    assert re.fullmatch('[a-z0-9]+_[0-9]{2}',profile['parent'])
    out=HERE/'evidence'/f"{profile['card']}_{args.attempt:02d}"
    if args.mode=='workspace':
        workspace(out,profile,args.attempt,limits,profile_path)
    elif args.mode=='retire':
        retire(out,profile,args.attempt)
    elif args.mode=='history_plan':
        history_plan(out,profile,args.attempt)
    elif args.mode=='history_recovery':
        history_recovery(out,profile,args.attempt)
    else:
        check_git_sources(out,profile,args.mode)


if __name__=='__main__':
    main()
