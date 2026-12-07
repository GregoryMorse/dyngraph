"""Small provenance/presentation controls; not substitutes for Lean checks."""
import json
import hashlib
from pathlib import Path
import re
import unittest
from rfg_enum.build_referee_interfaces import clean, named, prune_unused, OUT
from rfg_enum.generate_formal_paper_map import build_rows, paper_index, theorem_signature
from rfg_enum.summarize_referee_diagnostics import diagnostic_index


class RefereeRepairControls(unittest.TestCase):
    def test_clean_removes_priority_overrides_not_finiteness(self):
        source = ('run_elab Lean.modifyEnv id\nimport all Lean.Meta.Match.Match\n'
            'attribute [local instance 2000] Zero.ofOfNat0\n'
            'attribute [local instance] cycle_partition_finite\n')
        actual = clean(source)
        self.assertNotIn('run_elab',actual)
        self.assertNotIn('instance 2000',actual)
        self.assertIn('attribute [local instance] cycle_partition_finite',actual)

    def test_prune_follows_reopened_namespaces_and_dotted_uses(self):
        source = ('namespace ReducibleFlow.Statement\n'
            'theorem helper : True := by trivial\n'
            'def unused := 17\nend ReducibleFlow.Statement\n'
            'namespace ReducibleFlow.Statement\n'
            'theorem headline : True := helper.mpr\n'
            'end ReducibleFlow.Statement\n')
        actual, removed = prune_unused(source,{'headline'})
        self.assertIn('theorem helper',actual)
        self.assertIn('theorem headline',actual)
        self.assertNotIn('def unused',actual)
        self.assertEqual(removed,['ReducibleFlow.Statement.unused'])

    def test_named_principal_results(self):
        self.assertEqual(named('claim_massRecurrence_recurrence'),'publication_mass_recurrence')
        self.assertEqual(named('claim_terminalStructure_count'),'publication_terminal_fan_count')
        for subject,count in [('Rooted',5),('Arithmetic',34)]:
            source = (OUT/('Referee'+subject+'Challenge.lean')).read_text(encoding='utf-8')
            prefix = 'rooted_' if subject=='Rooted' else 'publication_'
            from rfg_enum.build_referee_audits import source_declarations
            names = [name for name,kind in source_declarations(source).items()
                     if kind=='theorem' and name.startswith('ReducibleFlow.Statement.'+prefix)]
            self.assertEqual(len(names),count)
            self.assertNotIn('run_elab',source)
            self.assertNotIn('import all Lean.Meta',source)
            self.assertNotIn('._proof_',source)
            self.assertNotRegex(source,r'attribute \[local instance \d+')

    def test_all_74_paper_labels_indexed_without_registry_claim(self):
        path = Path(__file__).with_name('PAPER_FORMAL_MAP.json')
        data = json.loads(path.read_text())
        rows = data['rows']
        self.assertEqual(data['schema_version'],2)
        self.assertEqual(rows,build_rows())
        self.assertEqual(len(rows),74)
        self.assertEqual(len({row['label'] for row in rows}),74)
        self.assertEqual(data['registry_revisions_pending'],
            not (path.parent/'formal/palomar/ACTIVE_RELEASE.json').is_file())
        formal = path.parent/'formal'
        self.assertTrue(all((formal/row['file']).is_file() for row in rows))
        self.assertEqual(sum(row['planned_registry_role']=='verified_support' for row in rows),30)

    def test_semantic_proof_links_never_use_positional_fallback(self):
        rows={row['label']:row for row in build_rows()}
        self.assertEqual(len(rows),74)
        expected={'thm:t2-mass':'publication_mass_recurrence',
            'thm:W':'rooted_labeled_counts', 'thm:vall':'every_root_species',
            'lem:uentry':'reducible_scc_header', 'lem:layers':'dag_longest_path_layers'}
        for label,name in expected.items():
            self.assertEqual(rows[label]['primary_root'].rsplit('.',1)[-1],name)
        for row in rows.values():
            self.assertIn('no positional fallback',row['selection_method'])
            self.assertTrue(row['proof_links'])
            self.assertTrue(all('Challenge' not in link['file'] for link in row['proof_links']))
        self.assertGreater(len(rows['prop:fmmdag']['proof_links']),5)
        self.assertGreater(len(rows['cor:t2-some-burnside']['proof_links']),1)
        self.assertNotIn('list_mass_assembly_empty',paper_index())

    def test_signature_keeps_let_bindings(self):
        text='theorem test :\n  let value := 2\n  value = 2 := by rfl\n'
        self.assertEqual(theorem_signature(text,0),'theorem test :\n  let value := 2\n  value = 2')
        prefix='def old := let value := 1; value\n-- let in an earlier declaration\n'
        text=prefix+'theorem next : True := by trivial\n'
        self.assertEqual(theorem_signature(text,len(prefix)),'theorem next : True')

    def test_readable_arithmetic_keeps_equations_and_layout_sensitive_terms(self):
        source=(OUT/'RefereeArithmeticChallenge.lean').read_text(encoding='utf-8')
        native=(OUT/'RefereeArithmeticSolution.lean').read_text(encoding='utf-8')
        self.assertLess(len(source.splitlines()),1000)
        self.assertIn('local notation "Determined("',source)
        self.assertIn('abbrev Values.headerMass',source)
        self.assertIn('Values.headerMass (fun v => 2^weight v-1)',source)
        self.assertIn('let determinant :=',source)
        self.assertNotIn('abbrev Determined',source)
        self.assertEqual(source.count('abbrev Values.'),native.count('abbrev Values.'))
        begin=source.index('structure PublicationArithmeticData1 where')
        end=source.index('def arithmeticData :',begin)
        fields=re.findall(r'(?m)^  ([A-Za-z][A-Za-z0-9_]*)\b',source[begin:end])
        self.assertEqual(len([name for name in fields if name!='arithmeticPrefix']),91)

    def test_compiler_receipts_not_upgraded_to_release(self):
        data = diagnostic_index()
        self.assertEqual(len(data['rows']),6)
        self.assertEqual(data['all_six_exact_source_compiler_diagnostics_pass'],
            all(row['current_source_has_historical_diagnostic'] for row in data['rows']))
        self.assertFalse(data['registry_ready'])
        self.assertFalse(data['official_Comparator_or_NanoDa_pass'])
        self.assertFalse(data['selfcore_explicit_construction_complete'])
        self.assertTrue(data['all_Challenge_caps_pass'])

    def test_structure_named_claims_and_no_count_oracle(self):
        source = (OUT/'RefereeStructureChallenge.lean').read_text(encoding='utf-8')
        self.assertNotIn('selfcoreCount',source)
        self.assertIn('def dagTable',source)
        self.assertIn('def flatStrongFormula',source)
        self.assertIn('def flatStrongNumber (n : Nat) : Nat := (flatStrongFormula n).toNat',source)
        self.assertIn('theorem flat_strong_program : ∀ n, flatStrongNumber n = (flatStrongFormula n).toNat',source)
        for name in ('every_root_geometry','single_entry_and_reversal','sharp_edge_bound',
                     'every_root_species','unique_entry_species','support_structure',
                     'rooted_cycle_index','unpointed_cycle_index'):
            self.assertIn('theorem '+name+' :',source)

    def test_native_rational_sum_instances_preserve_nested_nat_sums(self):
        from rfg_enum.build_referee_interfaces import pin_rational_sums
        names = ('sExp','sProduct','sCompose','cAdd','cExp','sQuotient','sLog',
                 'unrootedUEEOperator','eulerTrace')
        sample = ''.join('def '+name+' :=\n  (items.map (fun word => word.sum)).sum\n\n'
                         for name in names)
        actual = pin_rational_sums(sample)
        self.assertEqual(actual.count('word.sum'),len(names))
        for name in names:
            body = re.search(r'(?ms)^def '+name+r'\b.*?(?=^\S|\Z)',actual)[0]
            self.assertIn('@List.sum Rat',body)
            self.assertIn('instMulZeroClassOfSemiring',body)

    def test_series_ports_have_complete_recurrences_and_unique_native_outputs(self):
        from rfg_enum.build_referee_series import SERIES_PROGRAMS, series_contract
        from rfg_enum.build_referee_audits import PORTS, CONCRETE
        source = (OUT/'RefereeStructureChallenge.lean').read_text(encoding='utf-8')
        native = (OUT/'RefereeStructureSolution.lean').read_text(encoding='utf-8')
        self.assertEqual(len(SERIES_PROGRAMS),5)
        self.assertIn(series_contract()+' := by sorry',source)
        for name,(predicate,prefix,_) in SERIES_PROGRAMS.items():
            self.assertIn('ReducibleFlow.Statement.'+name,PORTS['Structure'])
            self.assertIn('ReducibleFlow.Statement.'+name,CONCRETE['Structure'])
            self.assertIn('def '+predicate+' (candidate :',native)
            self.assertIn('theorem '+prefix+'_native :',native)
            self.assertIn('theorem '+prefix+'_unique (candidate :',native)
        self.assertNotIn('native_decide',native)

    def test_finiteness_assumptions_are_explicit_in_instances(self):
        source=(OUT/'RefereeArithmeticChallenge.lean').read_text(encoding='utf-8')
        for name in ('finitePartitions','finiteFanBlocks','finitePartitionBlock',
                     'finiteSomewhereGraphs','finiteTwoRootGraphs','finiteTerminalGraphs'):
            self.assertRegex(source,r'instance '+name+r' \[Finite V\]')
        self.assertNotIn('include finiteV',source)
        self.assertIn('theorem factorial_program : Factorial = Nat.factorial',source)

    def test_rooted_concrete_ports_have_complete_observations(self):
        from rfg_enum.build_referee_interfaces import PROFILE_PORTS
        source=(OUT/'RefereeRootedChallenge.lean').read_text(encoding='utf-8')
        contract=source[source.index('theorem profile_constructors :'):]
        for name in PROFILE_PORTS:
            self.assertIn('ProfileValues ('+name,contract)
        self.assertIn('candidate.bound = bound ∧ candidate.multiplicity = multiplicity',source)
        self.assertIn('(cycleSuccessor p v).1 = v.1',contract)
        self.assertIn('(cycleSuccessor p v).2.val',contract)

    def test_identical_shared_reducibility_base(self):
        bases = []
        for subject in ('Rooted','Structure','Arithmetic'):
            source = (OUT/('Referee'+subject+'Challenge.lean')).read_text(encoding='utf-8')
            begin = source.index('def Loopless')
            finish = source.index('\n\n',source.index('inductive T1T2Collapse'))
            bases.append(source[begin:finish])
        self.assertEqual(bases[0],bases[1])
        self.assertEqual(bases[1],bases[2])

    def test_comparison_targets_distinguish_headlines_and_written_helpers(self):
        from rfg_enum.build_referee_audits import source_declarations
        plan = json.loads((OUT/'AUDIT_PLAN.json').read_text())
        for subject, entry in plan['subjects'].items():
            source = (OUT/('Referee'+subject+'Challenge.lean')).read_text(encoding='utf-8')
            written = {name for name,kind in source_declarations(source).items() if kind=='theorem'}
            written.update(entry['elaborated_instance_theorems'])
            config = json.loads((OUT/entry['config']).read_text())
            generated = set(entry['generated_supporting_theorem_targets'])
            self.assertEqual(set(config['theorem_names']),written|generated)
            self.assertEqual(written|generated,set(entry['principal_targets'])|set(entry['supporting_theorem_targets']))
            self.assertFalse(set(entry['principal_targets'])&set(entry['supporting_theorem_targets']))
            self.assertFalse(any('._proof_' in name for name in written))

    def test_generated_helpers_require_exact_theorem_types_and_supporting_roles(self):
        import copy
        import sys
        sys.path.insert(0,str(OUT))
        from verify_referee_release import checked_helper_targets
        name = 'ReducibleFlow.Statement.PublicationArithmeticData4._proof_4'
        entry = dict(generated_supporting_theorem_targets=[name],principal_targets=['headline'],
            supporting_theorem_targets=[name],generated_helper_audit_module='InspectRefereeHelperTargets')
        config = dict(theorem_names=['headline',name],challenge_module='RefereeArithmeticChallenge')
        audit = dict(source_module='RefereeArithmeticChallenge',native_context='InspectRefereeHelperTargets',
            native_model_body_import='PublicationArithmeticModels',all_helpers_checked=True,
            helpers=[dict(name=name,source_kind='theorem',native_kind='theorem',exact_type_equal=True,
                          universe_parameters_equal=True,native_axioms=[])])
        self.assertEqual(checked_helper_targets('Arithmetic',entry,config,audit),[name])
        for field,value in [('native_kind','axiom'),('exact_type_equal',False),
                            ('universe_parameters_equal',False),('native_axioms',['sorryAx'])]:
            bad = copy.deepcopy(audit)
            bad['helpers'][0][field] = value
            with self.assertRaises(ValueError): checked_helper_targets('Arithmetic',entry,config,bad)
        with self.assertRaises(ValueError): checked_helper_targets('Arithmetic',entry,config)
        with self.assertRaises(ValueError):
            checked_helper_targets('Arithmetic',dict(entry,principal_targets=[name]),config,audit)
        with self.assertRaises(ValueError):
            checked_helper_targets('Arithmetic',entry,dict(config,theorem_names=['headline',name,name+'.extra']),audit)

    def test_named_bounds_require_source_ranges_without_losing_comparisons(self):
        import sys
        sys.path.insert(0,str(OUT))
        from verify_referee_release import checked_helper_targets
        plan = json.loads((OUT/'AUDIT_PLAN.json').read_text())
        entry = plan['subjects']['Arithmetic']
        config = json.loads((OUT/entry['config']).read_text())
        names = entry['named_bound_theorem_targets']
        self.assertEqual(len(names),3)
        self.assertFalse(any('._proof_' in name for name in config['theorem_names']))
        rows = [dict(name=name,source_kind='theorem',native_kind='theorem',exact_type_equal=True,
                     universe_parameters_equal=True,native_axioms=[],source_declaration_range=True)
                for name in names]
        audit = dict(source_module='RefereeArithmeticChallenge',native_context='InspectRefereeHelperTargets',
                     native_model_body_import='PublicationArithmeticModels',all_helpers_checked=True,helpers=rows)
        self.assertEqual(checked_helper_targets('Arithmetic',entry,config,audit),sorted(names))
        rows[-1]['source_declaration_range'] = False
        with self.assertRaisesRegex(ValueError,'compiler-backed declaration range'):
            checked_helper_targets('Arithmetic',entry,config,audit)

    def test_gamma_bounds_are_explicit_in_both_record_fields(self):
        project = OUT.parent.parent
        models = project/'development/grouped_statement/arithmetic_theory/PublicationArithmeticModels.lean'
        for path in (OUT/'RefereeArithmeticChallenge.lean', models):
            source = path.read_text(encoding='utf-8')
            for name in ('gammaNumericCensus', 'gammaCompilerStep'):
                start = source.index('\n  '+name+' (word')
                end = source.index('\n  ',start+1)
                while source[end+3] == ' ':
                    end = source.index('\n  ',end+1)
                field = source[start:end]
                self.assertIn('arithmetic_census_word_index_lt word i',field)
                self.assertIn('arithmetic_census_orbit_index_lt word positive orbit',field)
                self.assertNotIn('(word[i.val]).fst',field)

    def test_referee_routes_preserve_74_rows_and_named_targets(self):
        from rfg_enum.prepare_referee_release import mapping
        rows = mapping()
        self.assertEqual(len(rows),74)
        self.assertEqual(sum(row['role']=='principal' for row in rows.values()),44)
        self.assertEqual(sum(row['role']=='verified_support' for row in rows.values()),30)
        for row in rows.values():
            if row['role']=='principal':
                self.assertTrue(row['compared_declarations'])
                self.assertFalse(any('._proof_' in name or name.endswith('publicationArithmetic')
                    for name in row['compared_declarations']))

    def test_strict_port_negative_controls(self):
        import sys
        sys.path.insert(0,str(OUT))
        from verify_referee_release import port_dag, partition, same_types, axiom_check
        data = dict(no_unregistered_computational_holes=True,registered_complete_value_holes=[],
                    registered_concrete_records=[],propositions=['headline','helper'])
        plan = dict(ports={'Rooted':[]},concrete_ports={'Rooted':[]})
        self.assertTrue(port_dag('Rooted',data,[],plan)['cycles_rejected'])
        bad = dict(data,no_unregistered_computational_holes=False)
        with self.assertRaises(ValueError): port_dag('Rooted',bad,[],plan)
        with self.assertRaises(ValueError): partition(data,{'theorem_names':['absent']})
        with self.assertRaises(ValueError): partition(data,{'theorem_names':['headline','headline']})
        with self.assertRaises(ValueError): same_types({'declarations':[]},{'declarations':[
            dict(name='other',canonical_type='False',universe_parameters=[])]})
        with self.assertRaises(ValueError): axiom_check(dict(permitted_axioms_only=True,
            root_axioms=[dict(axioms=['sorryAx'])]))

    def test_mode_selector_dependency_is_explicit_and_cycles_stay_rejected(self):
        import sys
        sys.path.insert(0,str(OUT))
        from verify_referee_release import port_dag
        prefix = 'ReducibleFlow.Formal.'
        mode, scc = prefix+'ElectionModeValid',prefix+'sccSetoid'
        record = 'ReducibleFlow.Statement.arithmeticData'
        names = [mode,scc,record]
        data = dict(no_unregistered_computational_holes=True,
            registered_concrete_records=[],registered_complete_value_holes=names)
        plan = dict(ports={'Arithmetic':names},concrete_ports={'Arithmetic':[]})

        def binding(name, dependencies):
            return dict(implementation=name,typed_satisfaction_and_uniqueness_checked=True,
                specification_closure=dict(permitted_axioms_only=True,root_axioms=[],
                    declarations=[dict(name=dependency) for dependency in dependencies]))

        bindings = [binding(mode,[scc]),binding(scc,[]),binding(record,[mode,scc])]
        result = port_dag('Arithmetic',data,bindings,plan)
        self.assertEqual(result['dependency_first_order'],[scc,mode,record])
        with self.assertRaises(ValueError):
            port_dag('Arithmetic',data,[binding(mode,[scc]),binding(scc,[mode]),
                binding(record,[mode,scc])],plan)
        with self.assertRaises(ValueError):
            port_dag('Arithmetic',data,[binding(mode,[]),binding(scc,[]),
                binding(record,[mode,scc])],plan)

    def test_elections_release_binds_documentation_to_current_inputs(self):
        project = OUT.parent.parent
        path = project/'palomar/ELECTIONS_RELEASE.json'
        if not path.is_file():
            return  # The pre-render snapshot has only its original release record.
        release = json.loads(path.read_text(encoding='utf-8'))
        inputs = release['inputs_relative_to_project']
        self.assertEqual(set(inputs), {'challenge','solution','comparator','metadata'})
        for item in inputs.values():
            self.assertEqual(item['sha256'],
                hashlib.sha256((project/item['path']).read_bytes()).hexdigest())
        challenge = (project/inputs['challenge']['path']).read_bytes()
        self.assertEqual(inputs['challenge']['lines'], len(challenge.splitlines()))
        self.assertEqual(inputs['challenge']['bytes'], len(challenge))
        self.assertLessEqual(len(challenge.splitlines()),1000)
        self.assertLessEqual(len(challenge),100*1024)
        config = json.loads((project/inputs['comparator']['path']).read_text())
        self.assertEqual(inputs['comparator']['compared_theorems'],len(config['theorem_names']))
        self.assertEqual(inputs['comparator']['compared_definitions'],len(config['definition_names']))
        plan = json.loads((OUT/'AUDIT_PLAN.json').read_text())
        principal = plan['subjects']['Arithmetic']['principal_targets']
        guide = (project/'README.md').read_text(encoding='utf-8').split(
            '## What the Elections statements count',1)[1].split('## Historical large-source control',1)[0]
        for name in principal:
            local = name.rsplit('.',1)[-1]
            if local.startswith('publication_'):
                self.assertIn('`'+local+'`',guide)
        coverage = release['coverage']
        mapped = json.loads((project/coverage['semantic_scope_crosswalk']).read_text())
        self.assertEqual(coverage['original_rows'],len(mapped['rows']))
        self.assertEqual(coverage['principal_across_three_interfaces'],mapped['principal_rows'])
        self.assertEqual(coverage['verified_support'],mapped['supporting_rows'])

    def test_saved_arithmetic_audit_rechecks_its_recorded_dependency_dag(self):
        import sys
        sys.path.insert(0,str(OUT))
        from verify_referee_release import port_dag
        evidence = OUT/'evidence'
        final = evidence/'REFEREE_VERIFICATION_REPORT.json'
        receipt_path = final if final.is_file() else evidence/'PARTIAL_FULL_SUPPORT_REPORT_20261112.json'
        receipt = json.loads(receipt_path.read_text())
        project = OUT.parent.parent
        if final.is_file() and (project/'palomar/ELECTIONS_RELEASE.json').is_file():
            # This receipt is checked against its frozen pre-render input
            # manifest, never the separately verified Elections release.
            historical = json.loads((project/'palomar/REFEREE_RELEASE.json').read_text())
            entry = historical['entries']['arithmetic']
            self.assertEqual(historical['verification_report_sha256'],
                hashlib.sha256(final.read_bytes()).hexdigest())
            self.assertEqual(receipt['audit_plan_sha256'],historical['audit_plan_sha256'])
            for kind in ('challenge','solution'):
                self.assertEqual(receipt['sources'][Path(entry[kind]).name],entry[kind+'_sha256'])
        else:
            for module in ('RefereeArithmeticChallenge','RefereeArithmeticSolution'):
                self.assertEqual(receipt['sources'][module+'.lean'],
                    hashlib.sha256((OUT/(module+'.lean')).read_bytes()).hexdigest())
        files = [('referee_arithmetic_data.json','referee_arithmetic_data.json'),
                 ('referee_arithmetic_ports.json','referee_arithmetic_ports.json')] if final.is_file() else [
                     ('ARITHMETIC_DATA_AUDIT_20261112.json','referee_arithmetic_data.json'),
                     ('ARITHMETIC_SPECIFIED_VALUES_20261112.json','referee_arithmetic_ports.json')]
        for saved,original in files:
            self.assertEqual(receipt['evidence_sha256'][original],
                hashlib.sha256((evidence/saved).read_bytes()).hexdigest())
        data = json.loads((evidence/files[0][0]).read_text())
        ports = json.loads((evidence/files[1][0]).read_text())
        plan = json.loads((OUT/'AUDIT_PLAN.json').read_text())
        result = port_dag('Arithmetic',data,ports['bindings'],plan)
        self.assertTrue(result['cycles_rejected'])
        self.assertEqual(len(result['dependency_first_order']),9)
        self.assertEqual(receipt['success'],final.is_file())


if __name__ == '__main__':
    unittest.main()
